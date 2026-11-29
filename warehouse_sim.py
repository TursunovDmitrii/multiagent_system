#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Стенд для лабораторной работы № 2: склад с роботами.

Реализованы четыре механизма распределения задач:
    central  — центральная диспетчеризация;
    cnp      — контрактная сеть;
    auction  — аукцион;
    hybrid   — гибрид (центр планирует, зоны решают локально).

И три профиля среды:
    stable   — всё исправно, ровный поток заказов;
    peak     — резкий рост потока;
    unstable — периодические отказы узлов по сценарию.

Запуск одного прогона:
    python warehouse_sim.py --mechanism cnp --profile unstable --steps 600

Сравнение всех механизмов на всех профилях:
    python warehouse_sim.py --compare

Зависимостей нет, нужен Python 3.9+.
"""

import argparse
import json
import os
import random
import statistics
import sys
from collections import deque
from dataclasses import dataclass, field

# --- размеры склада -------------------------------------------------------
W, H = 16, 9
CHARGERS = [(0, 2), (0, 4), (0, 6)]
DROP_STATION = (15, 7)
PICK_CELLS = [(x, y) for x in range(1, 13) for y in range(1, H) if y % 2 == 1]
ZONE_COLUMNS = {"A": range(1, 4), "B": range(4, 7), "C": range(7, 10), "D": range(10, 13)}
NARROW_X = {2, 5, 8, 11}
ZONE_CAPACITY = 4
ROBOT_COUNT = 8

PICK_TICKS = 2
DROP_TICKS = 2
CHARGE_TICKS = 8
SERVICE_TICKS = 1
SOC_FULL, SOC_LOW, SOC_CRIT = 100, 22, 8
LEASE_TTL = 12
WAIT_LIMIT = 40
TASK_DEADLINE = 160


def zone_of(cell):
    x, y = cell
    for z, cols in ZONE_COLUMNS.items():
        if x in cols:
            return z
    return None


def is_narrow(cell):
    return cell[0] in NARROW_X


def manhattan(a, b):
    return abs(a[0] - b[0]) + abs(a[1] - b[1])


def bfs(start, goal):
    """Кратчайший путь по клеткам склада (сетка, четыре направления)."""
    if start == goal:
        return [start]
    prev = {start: None}
    q = deque([start])
    while q:
        cur = q.popleft()
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            nxt = (cur[0] + dx, cur[1] + dy)
            if not (0 <= nxt[0] < W and 0 <= nxt[1] < H) or nxt in prev:
                continue
            prev[nxt] = cur
            if nxt == goal:
                path = [nxt]
                while prev[path[-1]] is not None:
                    path.append(prev[path[-1]])
                return list(reversed(path))
            q.append(nxt)
    return []


@dataclass
class Task:
    tid: int
    pick: tuple
    drop: tuple
    created: int
    deadline: int
    robot: int = -1
    done: int = -1


@dataclass
class Robot:
    rid: int
    pos: tuple
    soc: int = SOC_FULL
    state: str = "IDLE"
    task: Task = None
    path: list = field(default_factory=list)
    wait: int = 0
    budget: int = 50
    dead: bool = False
    busy: int = 0
    created: int = 0


class Warehouse:
    def __init__(self, mechanism, profile, seed=1, steps=600, verbose=False, log_path=None):
        self.rng = random.Random(seed)
        self.mechanism = mechanism
        self.profile = profile
        self.steps = steps
        self.verbose = verbose
        self.log_path = log_path
        self.log = []

        self.tick = 0
        self.messages = 0
        self.conflicts = 0
        self.tasks = []
        self.queue = []
        self.board = []
        self.next_task = 0
        self.completed = 0
        self.late = 0
        self.cycles = []
        self.stuck = 0

        # состояние узлов
        self.dispatcher_down = False
        self.network_down = False
        self.charging_down = False
        self.zone_down = set()
        self.faults = []          # расписание отказов [(tick, kind, arg, duration)]
        self.fault_log = []

        self.leases = {}          # cell -> (robot_id, expire_tick)

        self.robots = [Robot(rid=i, pos=(13, 1 + (i % 4) * 2)) for i in range(ROBOT_COUNT)]
        self.chargers = {c: None for c in CHARGERS}
        self.stats = {}

        self.build_faults()

    # --- отказы -----------------------------------------------------------
    def build_faults(self):
        if self.profile != "unstable":
            return
        self.faults = [
            (80, "dispatcher", None, 70),
            (200, "zone", "B", 40),
            (250, "robot", 2, 0),
            (300, "network", None, 30),
            (360, "dispatcher", None, 60),
            (430, "charging", None, 45),
        ]

    def apply_faults(self):
        for t, kind, arg, dur in self.faults:
            if t != self.tick:
                continue
            if kind == "dispatcher":
                self.dispatcher_down = True
                self.fault_log.append((t, "диспетчер недоступен"))
            elif kind == "zone":
                self.zone_down.add(arg)
                self.fault_log.append((t, "агент зоны %s недоступен" % arg))
            elif kind == "robot":
                self.robots[arg].dead = True
                self.fault_log.append((t, "робот-%d отказал" % arg))
            elif kind == "network":
                self.network_down = True
                self.fault_log.append((t, "связь потеряна"))
            elif kind == "charging":
                self.charging_down = True
                self.fault_log.append((t, "зарядка недоступна"))

    def restore_faults(self):
        for t, kind, arg, dur in self.faults:
            if dur and t + dur == self.tick:
                if kind == "dispatcher":
                    self.dispatcher_down = False
                    self.fault_log.append((t + dur, "диспетчер восстановлен"))
                elif kind == "zone":
                    self.zone_down.discard(arg)
                    self.fault_log.append((t + dur, "зона %s восстановлена" % arg))
                elif kind == "network":
                    self.network_down = False
                    self.fault_log.append((t + dur, "связь восстановлена"))
                elif kind == "charging":
                    self.charging_down = False
                    self.fault_log.append((t + dur, "зарядка восстановлена"))

    # --- сообщения --------------------------------------------------------
    def send(self, kind, src, dst, payload=None):
        """Единая точка учёта обмена: каждое сообщение считается."""
        if self.network_down:
            return False
        self.messages += 1
        self.log.append({"t": self.tick, "msg": kind, "from": src, "to": dst,
                         "payload": payload})
        return True

    # --- заказы -----------------------------------------------------------
    def arrival_period(self):
        return {"stable": 14, "peak": 12, "unstable": 14}[self.profile]

    def spawn_tasks(self):
        if self.tick % self.arrival_period() != 0:
            return
        # волна заказов: несколько заданий в одну зону (типично для потока магазинов)
        burst = 2 if (self.profile == "peak" or self.rng.random() < 0.4) else 1
        zone = self.rng.choice(list(ZONE_COLUMNS))
        cells = [c for c in PICK_CELLS if zone_of(c) == zone]
        for _ in range(burst):
            pick = self.rng.choice(cells)
            task = Task(self.next_task, pick, DROP_STATION, self.tick,
                        self.tick + TASK_DEADLINE)
            self.next_task += 1
            self.tasks.append(task)
            self.queue.append(task)
            if self.mechanism in ("cnp", "auction"):
                self.board.append(task)   # задание объявлено на общей доске

    # --- ресурсы ----------------------------------------------------------
    def release_expired(self):
        for cell, (rid, until) in list(self.leases.items()):
            if until <= self.tick:
                del self.leases[cell]

    def request_lease(self, robot, cell):
        """Аренда узкой клетки у агента зоны."""
        z = zone_of(cell)
        if z is None:
            return True
        if z in self.zone_down:
            return False
        holder = self.leases.get(cell)
        if holder and holder[0] != robot.rid:
            return False
        busy = sum(1 for c, (r, _) in self.leases.items() if zone_of(c) == z and r != robot.rid)
        if busy >= ZONE_CAPACITY:
            return False
        self.send("request", "robot-%d" % robot.rid, "zone-%s" % z, {"cell": cell})
        self.send("agree", "zone-%s" % z, "robot-%d" % robot.rid, {"cell": cell})
        self.leases[cell] = (robot.rid, self.tick + LEASE_TTL)
        return True

    # --- механизмы --------------------------------------------------------
    def zone_load(self, zone):
        return sum(1 for r in self.robots if not r.dead and r.task and zone_of(r.task.pick) == zone)

    def cost(self, robot, task, aware=True):
        """Оценка задания. aware=True — учитывается загрузка целевой зоны."""
        dist = manhattan(robot.pos, task.pick) + manhattan(task.pick, task.drop)
        load = self.zone_load(zone_of(task.pick)) if aware else 0
        battery = max(0, (60 - robot.soc)) // 10
        return dist + 3 * load + battery

    def assign_central(self):
        """М1: назначает только диспетчер, с полным знанием загрузки зон."""
        if self.dispatcher_down:
            return
        idle = [r for r in self.robots if not r.dead and r.state == "IDLE" and r.soc > SOC_LOW]
        while self.queue and idle:
            task = self.queue[0]
            robot = min(idle, key=lambda r: self.cost(r, task, aware=True))
            self.queue.pop(0)
            self.send("award", "dispatcher", "robot-%d" % robot.rid, {"task": task.tid})
            self.bind(robot, task)
            idle.remove(robot)

    def assign_cnp(self):
        """М2: диспетчер объявляет задание, роботы присылают предложения."""
        idle = [r for r in self.robots if not r.dead and r.state == "IDLE" and r.soc > SOC_LOW]
        if self.dispatcher_down:
            # задания уже объявлены: исполнители разбирают их сами
            for task in list(self.board):
                if task.robot >= 0:
                    self.board.remove(task)
                    continue
                for robot in idle:
                    if self.cost(robot, task, aware=False) <= 12:
                        self.send("claim", "robot-%d" % robot.rid, "board", {"task": task.tid})
                        self.board.remove(task)
                        if task in self.queue:
                            self.queue.remove(task)
                        self.bind(robot, task)
                        idle.remove(robot)
                        break
            return
        if not self.queue or not idle:
            return
        task = self.queue[0]
        self.send("cfp", "dispatcher", "all", {"task": task.tid})
        offers = []
        for robot in idle:
            self.send("propose", "robot-%d" % robot.rid, "dispatcher",
                      {"task": task.tid, "bid": self.cost(robot, task, aware=False)})
            offers.append((self.cost(robot, task, aware=False), robot))
        if not offers:
            return
        offers.sort(key=lambda x: (x[0], x[1].rid))
        _, winner = offers[0]
        self.queue.pop(0)
        self.send("award", "dispatcher", "robot-%d" % winner.rid, {"task": task.tid})
        self.bind(winner, task)

    def assign_auction(self):
        """М3: победитель — минимальная ставка; загрузка зон не учитывается."""
        idle = [r for r in self.robots if not r.dead and r.state == "IDLE" and r.soc > SOC_LOW]
        if self.dispatcher_down:
            for task in list(self.board):
                if task.robot >= 0:
                    self.board.remove(task)
                    continue
                for robot in idle:
                    self.send("bid", "robot-%d" % robot.rid, "board", {"task": task.tid})
                    self.board.remove(task)
                    if task in self.queue:
                        self.queue.remove(task)
                    self.bind(robot, task)
                    idle.remove(robot)
                    break
            return
        if not self.queue or not idle:
            return
        task = self.queue[0]
        self.send("announce", "dispatcher", "all", {"task": task.tid})
        best = None
        for robot in idle:
            if robot.budget <= 0:
                continue
            # ставка считается только по расстоянию: загрузка зоны не учитывается
            bid = manhattan(robot.pos, task.pick)
            self.send("bid", "robot-%d" % robot.rid, "dispatcher", {"task": task.tid, "bid": bid})
            if best is None or bid < best[0]:
                best = (bid, robot)
        if best is None:
            return
        _, winner = best
        winner.budget -= 1
        self.queue.pop(0)
        self.send("award", "dispatcher", "robot-%d" % winner.rid, {"task": task.tid})
        self.bind(winner, task)

    def assign_hybrid(self):
        """М4: диспетчер отдаёт задание зоне, зона — роботу; при отказе центра зоны работают сами."""
        if not self.queue:
            return
        idle = [r for r in self.robots if not r.dead and r.state == "IDLE" and r.soc > SOC_LOW]
        if not idle:
            return
        while self.queue:
            task = self.queue[0]
            z = zone_of(task.pick) or "A"
            if z in self.zone_down:
                return
            # агент зоны не пускает в зону больше роботов, чем она вмещает
            if self.zone_load(z) >= ZONE_CAPACITY:
                return
            inside = [r for r in idle if zone_of(r.pos) == z]
            candidates = inside or idle
            robot = min(candidates, key=lambda r: self.cost(r, task, aware=True))
            if self.dispatcher_down:
                self.send("assignment", "zone-%s" % z, "robot-%d" % robot.rid, {"task": task.tid})
            else:
                self.send("route", "dispatcher", "zone-%s" % z, {"task": task.tid})
                self.send("assignment", "zone-%s" % z, "robot-%d" % robot.rid, {"task": task.tid})
            self.queue.pop(0)
            self.bind(robot, task)
            idle.remove(robot)
            if not idle:
                return

    def bind(self, robot, task):
        robot.task = task
        robot.state = "TO_PICK"
        robot.path = bfs(robot.pos, task.pick)[1:]
        task.robot = robot.rid

    # --- движение ---------------------------------------------------------
    def move(self, robot):
        if not robot.path:
            return
        nxt = robot.path[0]
        if is_narrow(nxt) and not self.request_lease(robot, nxt):
            if robot.wait == 0:
                self.conflicts += 1     # спор за проход засчитывается один раз
            robot.wait += 1
            if robot.wait > WAIT_LIMIT:
                self.abort(robot)
            return
        robot.wait = 0
        robot.path.pop(0)
        robot.pos = nxt
        robot.soc = max(0, robot.soc - 1)
        robot.busy += 1
        if robot.soc <= SOC_CRIT:
            robot.state = "TO_CHARGE"
            robot.task = None

    def abort(self, robot):
        """Не дождались ресурса — задание возвращается в очередь."""
        if robot.task:
            task = robot.task
            task.robot = -1
            self.queue.append(task)
            if self.mechanism in ("cnp", "auction"):
                self.board.append(task)
        robot.task = None
        robot.state = "IDLE"
        robot.path = []
        robot.wait = 0

    def step_robot(self, robot):
        if robot.dead:
            return
        st = robot.state
        if st == "IDLE":
            if robot.soc <= SOC_LOW:
                self.start_charge(robot)
            return
        if st == "TO_CHARGE":
            self.start_charge(robot)
            return
        if st == "CHARGE":
            robot.soc = min(SOC_FULL, robot.soc + 12)
            if robot.soc >= SOC_FULL:
                for c, holder in self.chargers.items():
                    if holder == robot.rid:
                        self.chargers[c] = None
                robot.state = "IDLE"
            return
        if st == "TO_PICK":
            if robot.pos == robot.task.pick:
                robot.state = "PICK"
                robot.wait = 0
            else:
                self.move(robot)
            return
        if st == "PICK":
            if robot.wait < PICK_TICKS:
                robot.wait += 1
            else:
                robot.state = "TO_DROP"
                robot.path = bfs(robot.pos, robot.task.drop)[1:]
                robot.wait = 0
            return
        if st == "TO_DROP":
            if robot.pos == robot.task.drop:
                robot.state = "DROP"
                robot.wait = 0
            else:
                self.move(robot)
            return
        if st == "DROP":
            if robot.wait < DROP_TICKS:
                robot.wait += 1
            else:
                self.finish(robot)

    def start_charge(self, robot):
        if self.charging_down:
            robot.wait += 1
            return
        free = [c for c, holder in self.chargers.items() if holder is None]
        if not free:
            robot.wait += 1
            if robot.wait > WAIT_LIMIT:
                robot.state = "IDLE"
                robot.wait = 0
            return
        slot = min(free, key=lambda c: manhattan(robot.pos, c))
        if robot.pos != slot:
            robot.state = "TO_CHARGE"
            robot.path = bfs(robot.pos, slot)[1:] or []
            if robot.path:
                self.move(robot)
                return
        self.send("request", "robot-%d" % robot.rid, "charging", {"slot": slot})
        self.send("accept", "charging", "robot-%d" % robot.rid, {"slot": slot})
        self.chargers[slot] = robot.rid
        robot.state = "CHARGE"
        robot.wait = 0

    def finish(self, robot):
        task = robot.task
        task.done = self.tick
        self.completed += 1
        if self.tick > task.deadline:
            self.late += 1
        self.cycles.append(self.tick - task.created)
        robot.budget += 2
        robot.task = None
        robot.state = "IDLE"
        self.send("inform", "robot-%d" % robot.rid, "dispatcher", {"task": task.tid, "done": True})

    # --- шаг симуляции ----------------------------------------------------
    def step(self):
        self.tick += 1
        self.apply_faults()
        self.restore_faults()
        self.release_expired()
        self.spawn_tasks()

        if self.mechanism == "central":
            self.assign_central()
        elif self.mechanism == "cnp":
            self.assign_cnp()
        elif self.mechanism == "auction":
            self.assign_auction()
        else:
            self.assign_hybrid()

        for robot in self.robots:
            self.step_robot(robot)

        waiting = [t for t in self.tasks if t.done < 0 and self.tick - t.created > 120]
        self.stuck = len(waiting)

    def run(self):
        for _ in range(self.steps):
            self.step()
            if self.verbose and self.tick % 40 == 0:
                self.print_status()
        return self.summary()

    # --- вывод ------------------------------------------------------------
    def print_status(self):
        if not getattr(self, "_legend_shown", False):
            print("обозначения карты: цифра — робот, C — зарядка, S — пост отгрузки,")
            print("                    | — узкий проход (нужна аренда), . — зона хранения")
            self._legend_shown = True
        cells = {}
        for r in self.robots:
            if not r.dead:
                cells[r.pos] = str(r.rid)
        print("t=%3d  роботов в работе: %d  очередь: %d  сообщений: %d"
              % (self.tick, sum(1 for r in self.robots if r.task), len(self.queue), self.messages))
        for y in range(H - 1, -1, -1):
            row = ""
            for x in range(W):
                if (x, y) in CHARGERS:
                    row += "C" if not cells.get((x, y)) else cells[(x, y)]
                elif (x, y) == DROP_STATION:
                    row += "S"
                elif is_narrow((x, y)):
                    row += "|" if not cells.get((x, y)) else cells[(x, y)]
                elif cells.get((x, y)):
                    row += cells[(x, y)]
                elif zone_of((x, y)):
                    row += "."
                else:
                    row += " "
            print("  " + row)
        print()

    def summary(self):
        avg_cycle = statistics.mean(self.cycles) if self.cycles else 0
        motors = max(1, len([r for r in self.robots if not r.dead]))
        result = {
            "mechanism": self.mechanism,
            "profile": self.profile,
            "tasks": len(self.tasks),
            "done": self.completed,
            "late": self.late,
            "avg_cycle": round(avg_cycle, 1),
            "messages": self.messages,
            "msg_per_task": round(self.messages / max(1, self.completed), 1),
            "conflicts": self.conflicts,
            "stuck": self.stuck,
            "dead_robots": sum(1 for r in self.robots if r.dead),
            "faults": len(self.fault_log),
        }
        if self.log_path:
            with open(self.log_path, "w", encoding="utf-8") as f:
                for rec in self.log:
                    f.write(json.dumps(rec, ensure_ascii=False) + "\n")
        return result


def run_one(mechanism, profile, seed, steps, verbose=False, log_path=None):
    sim = Warehouse(mechanism, profile, seed=seed, steps=steps, verbose=verbose,
                    log_path=log_path)
    return sim.run(), sim


def compare(steps=600, seed=1):
    rows = []
    for profile in ("stable", "peak", "unstable"):
        for mechanism in ("central", "cnp", "auction", "hybrid"):
            res, _ = run_one(mechanism, profile, seed, steps)
            rows.append(res)
    header = "%-8s %-9s %5s %5s %5s %6s %7s %6s %5s" % (
        "мех.", "профиль", "задач", "сдано", "проср.", "цикл", "сообщ/з", "конфл.", "зависл.")
    print(header)
    print("-" * len(header))
    for r in rows:
        print("%-8s %-9s %5d %5d %5d %6.1f %7.1f %6d %5d" % (
            r["mechanism"], r["profile"], r["tasks"], r["done"], r["late"],
            r["avg_cycle"], r["msg_per_task"], r["conflicts"], r["stuck"]))
    return rows


def main():
    ap = argparse.ArgumentParser(description="Стенд склада с роботами (ЛР2)")
    ap.add_argument("--mechanism", choices=["central", "cnp", "auction", "hybrid"],
                    default="hybrid", help="механизм распределения задач")
    ap.add_argument("--profile", choices=["stable", "peak", "unstable"],
                    default="stable", help="профиль среды")
    ap.add_argument("--steps", type=int, default=600, help="длительность прогона в тактах")
    ap.add_argument("--seed", type=int, default=1, help="зерно случайности")
    ap.add_argument("--verbose", action="store_true", help="печатать карту склада")
    ap.add_argument("--log", default=None, help="файл журнала (JSONL)")
    ap.add_argument("--compare", action="store_true", help="сравнить все механизмы")
    args = ap.parse_args()

    if args.compare:
        compare(args.steps, args.seed)
        return

    res, sim = run_one(args.mechanism, args.profile, args.seed, args.steps,
                       verbose=args.verbose, log_path=args.log)
    print("Механизм: %s   профиль: %s   тактов: %d" % (res["mechanism"], res["profile"], args.steps))
    print("Заданий: %d   выполнено: %d   с опозданием: %d   зависло: %d"
          % (res["tasks"], res["done"], res["late"], res["stuck"]))
    print("Средний цикл: %.1f такта   сообщений на задание: %.1f   конфликтов: %d"
          % (res["avg_cycle"], res["msg_per_task"], res["conflicts"]))
    print("Отказов в прогоне: %d" % res["faults"])
    for t, what in sim.fault_log[:10]:
        print("  t=%d  %s" % (t, what))
    if args.log:
        print("Журнал записан: %s" % args.log)


if __name__ == "__main__":
    main()
