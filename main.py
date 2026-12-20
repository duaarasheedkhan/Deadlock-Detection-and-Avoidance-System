#!/usr/bin/env python3
"""
DeadlockLab - Deadlock Detection and Avoidance Tool  (single-file edition)
===========================================================================
Operating Systems semester project
Authors : Duaa Rasheed (01-134242-040), Maarij Niazi (01-134242-059)

Features
--------
* Banker's algorithm : safety check, safe-sequence finder (one / all / count), resource-request simulation
* Deadlock detection : multiple-instance detection algorithm + recovery (victim) ranking
* Resource-allocation graph : assignment / request / claim edges, cycle finding, wait-for graph, DOT export
* Two interfaces : command line and a pastel Tkinter GUI

How to run (VS Code: open this file and press the Run button, or use the terminal)
----------------------------------------------------------------------------------
    python main.py                      -> opens the web GUI in your browser (Python backend)
    python main.py tk                   -> simpler Tkinter window (optional)
    python main.py demo                 -> run all built-in samples
    python main.py selftest             -> built-in correctness checks
    python main.py safety textbook --all
    python main.py request textbook --process P1 --vector 1 0 2
    python main.py detect deadlock
    python main.py graph deadlock --dot rag.dot
    python main.py samples              -> write the samples as JSON files you can edit
    python main.py safety my_system.json  (any JSON file in the documented format)

Built-in sample names: textbook, unsafe, deadlock, cycle, philosophers.
Requires Python 3.9+ and a web browser (standard library only). The optional 'tk' window needs Tkinter.
"""
from __future__ import annotations

import argparse
import http.server
import itertools
import json
import os
import sys
import threading
import webbrowser
from dataclasses import dataclass, field
from enum import Enum
from functools import lru_cache
from typing import Dict, List, Optional, Set

try:
    import math
    import tkinter as tk
    import tkinter.font as tkfont
    from tkinter import filedialog, messagebox, ttk
    HAVE_TK = True
except Exception:          # Tkinter missing: CLI still works
    HAVE_TK = False


# ==========================================================================
# BUILT-IN SAMPLE SYSTEMS
# ==========================================================================

SAMPLES = {
    'textbook': {
        'name': "Textbook example (safe state)",
        'processes': ["P0", "P1", "P2", "P3", "P4"],
        'resources': ["A", "B", "C"],
        'available': [3, 3, 2],
        'allocation': [[0, 1, 0], [2, 0, 0], [3, 0, 2], [2, 1, 1], [0, 0, 2]],
        'max': [[7, 5, 3], [3, 2, 2], [9, 0, 2], [2, 2, 2], [4, 3, 3]],
    },
    'unsafe': {
        'name': "Unsafe state (no safe sequence)",
        'processes': ["P0", "P1", "P2", "P3", "P4"],
        'resources': ["A", "B", "C"],
        'available': [0, 1, 0],
        'allocation': [[0, 1, 0], [2, 0, 0], [3, 0, 2], [2, 1, 1], [0, 0, 2]],
        'max': [[7, 5, 3], [3, 2, 2], [9, 0, 2], [2, 2, 2], [4, 3, 3]],
    },
    'deadlock': {
        'name': "Circular wait (deadlock)",
        'processes': ["P0", "P1", "P2"],
        'resources': ["A", "B", "C"],
        'available': [0, 0, 0],
        'allocation': [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
        'max': [[1, 1, 0], [0, 1, 1], [1, 0, 1]],
        'request': [[0, 1, 0], [0, 0, 1], [1, 0, 0]],
    },
    'cycle': {
        'name': "Cycle without deadlock (multi-instance)",
        'processes': ["P0", "P1", "P2"],
        'resources': ["A", "B"],
        'available': [0, 0],
        'allocation': [[1, 0], [0, 1], [1, 0]],
        'max': [[1, 1], [1, 1], [1, 0]],
        'request': [[0, 1], [1, 0], [0, 0]],
    },
    'philosophers': {
        'name': "Dining philosophers (5 forks, all hold left fork)",
        'processes': ["Phil0", "Phil1", "Phil2", "Phil3", "Phil4"],
        'resources': ["F0", "F1", "F2", "F3", "F4"],
        'available': [0, 0, 0, 0, 0],
        'allocation': [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]],
        'max': [[1, 1, 0, 0, 0], [0, 1, 1, 0, 0], [0, 0, 1, 1, 0], [0, 0, 0, 1, 1], [1, 0, 0, 0, 1]],
        'request': [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0]],
    },
}


# ==========================================================================
# MODEL: SystemState
# ==========================================================================

import json
from dataclasses import dataclass, field
from typing import List

Vector = List[int]


@dataclass
class SystemState:
    processes: List[str]
    resources: List[str]
    allocation: List[Vector]
    max_claim: List[Vector]
    available: Vector
    request: List[Vector] = field(default_factory=list)
    name: str = "untitled"

    def __post_init__(self) -> None:
        if not self.request:
            self.request = [[0] * len(self.resources) for _ in self.processes]

    # ------------------------------------------------------------------ basics
    @property
    def n(self) -> int:
        """Number of processes."""
        return len(self.processes)

    @property
    def m(self) -> int:
        """Number of resource types."""
        return len(self.resources)

    def need(self) -> List[Vector]:
        """Remaining need matrix (never negative)."""
        return [
            [max(0, self.max_claim[i][j] - self.allocation[i][j]) for j in range(self.m)]
            for i in range(self.n)
        ]

    def totals(self) -> Vector:
        """Total instances of each resource type in the system."""
        return [
            self.available[j] + sum(self.allocation[i][j] for i in range(self.n))
            for j in range(self.m)
        ]

    def pid(self, label) -> int:
        """Resolve a process label (``"P1"``) or numeric index to an index."""
        if isinstance(label, int):
            if 0 <= label < self.n:
                return label
            raise ValueError(f"process index {label} out of range")
        if label in self.processes:
            return self.processes.index(label)
        if str(label).isdigit() and int(label) < self.n:
            return int(label)
        raise ValueError(f"unknown process '{label}' (known: {', '.join(self.processes)})")

    def copy(self) -> "SystemState":
        return SystemState(
            list(self.processes),
            list(self.resources),
            [r[:] for r in self.allocation],
            [r[:] for r in self.max_claim],
            self.available[:],
            [r[:] for r in self.request],
            self.name,
        )

    # -------------------------------------------------------------- validation
    def validate(self) -> List[str]:
        """Return a list of human-readable problems (empty list = valid)."""
        errs: List[str] = []
        n, m = self.n, self.m
        if n == 0 or m == 0:
            errs.append("need at least one process and one resource type")
            return errs
        if len(set(self.processes)) != n:
            errs.append("process names must be unique")
        if len(set(self.resources)) != m:
            errs.append("resource names must be unique")
        if len(self.available) != m:
            errs.append(f"available must have {m} entries")
        for label, mat in (("allocation", self.allocation), ("max", self.max_claim),
                           ("request", self.request)):
            if len(mat) != n or any(len(r) != m for r in mat):
                errs.append(f"{label} must be a {n} x {m} matrix")
        if errs:
            return errs
        for label, mat in (("allocation", self.allocation), ("max", self.max_claim),
                           ("request", self.request)):
            if any(v < 0 for r in mat for v in r):
                errs.append(f"{label} contains a negative value")
        if any(v < 0 for v in self.available):
            errs.append("available contains a negative value")
        for i in range(n):
            for j in range(m):
                if self.allocation[i][j] > self.max_claim[i][j]:
                    errs.append(
                        f"{self.processes[i]} holds more of {self.resources[j]} "
                        f"({self.allocation[i][j]}) than its maximum claim ({self.max_claim[i][j]})"
                    )
        return errs

    # --------------------------------------------------------------------- I/O
    def to_dict(self) -> dict:
        return {
            "name": self.name,
            "processes": self.processes,
            "resources": self.resources,
            "available": self.available,
            "allocation": self.allocation,
            "max": self.max_claim,
            "request": self.request,
        }

    @classmethod
    def from_dict(cls, d: dict) -> "SystemState":
        procs = list(d["processes"])
        res = list(d["resources"])
        alloc = [list(map(int, r)) for r in d["allocation"]]
        req = [list(map(int, r)) for r in d.get("request", [])]
        if "max" in d:
            mx = [list(map(int, r)) for r in d["max"]]
        else:  # detection-only file: claim = what is held + what is awaited
            req_or_zero = req or [[0] * len(res) for _ in procs]
            mx = [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(alloc, req_or_zero)]
        return cls(procs, res, alloc, mx, list(map(int, d["available"])), req,
                   d.get("name", "untitled"))

    @classmethod
    def load(cls, path: str) -> "SystemState":
        with open(path, "r", encoding="utf-8") as fh:
            state = cls.from_dict(json.load(fh))
        if state.name == "untitled":
            state.name = path.replace("\\", "/").rsplit("/", 1)[-1]
        errs = state.validate()
        if errs:
            raise ValueError("invalid system state:\n  - " + "\n  - ".join(errs))
        return state

    def save(self, path: str) -> None:
        with open(path, "w", encoding="utf-8") as fh:
            json.dump(self.to_dict(), fh, indent=2)
            fh.write("\n")


def load_state(arg: str) -> "SystemState":
    """Load a state from a JSON file path, or from a built-in sample key (e.g. 'textbook')."""
    if os.path.exists(arg):
        return SystemState.load(arg)
    if arg in SAMPLES:
        return SystemState.from_dict(SAMPLES[arg])
    raise ValueError(f"'{arg}' is neither a file nor a built-in sample ({', '.join(SAMPLES)})")


# ==========================================================================
# BANKER'S ALGORITHM (avoidance)
# ==========================================================================

from dataclasses import dataclass
from enum import Enum
from functools import lru_cache
from typing import List, Optional



def leq(a: Vector, b: Vector) -> bool:
    """Component-wise a <= b."""
    return all(x <= y for x, y in zip(a, b))


def vadd(a: Vector, b: Vector) -> Vector:
    return [x + y for x, y in zip(a, b)]


def vsub(a: Vector, b: Vector) -> Vector:
    return [x - y for x, y in zip(a, b)]


@dataclass
class SafetyStep:
    process: int
    work_before: Vector
    need: Vector
    work_after: Vector


@dataclass
class SafetyResult:
    safe: bool
    sequence: List[int]
    steps: List[SafetyStep]
    final_work: Vector
    stuck: List[int]


def safety_algorithm(state: SystemState) -> SafetyResult:
    """Textbook safety algorithm.

    Work = Available; repeatedly pick an unfinished process whose Need <= Work,
    let it finish and add its Allocation back to Work. If every process finishes the
    state is safe and the order of finishing is a safe sequence.
    """
    n = state.n
    need = state.need()
    work = list(state.available)
    finish = [False] * n
    seq: List[int] = []
    steps: List[SafetyStep] = []
    progress = True
    while progress:
        progress = False
        for i in range(n):
            if not finish[i] and leq(need[i], work):
                after = vadd(work, state.allocation[i])
                steps.append(SafetyStep(i, work[:], need[i][:], after))
                work = after
                finish[i] = True
                seq.append(i)
                progress = True
    stuck = [i for i in range(n) if not finish[i]]
    return SafetyResult(len(seq) == n, seq, steps, work, stuck)


# --------------------------------------------------------- all safe sequences
def _context(state: SystemState):
    n = state.n
    if n > 20:
        raise ValueError("safe-sequence enumeration supports at most 20 processes")
    need = state.need()
    alloc = state.allocation

    def work_for(mask: int) -> Vector:
        w = list(state.available)
        for i in range(n):
            if mask >> i & 1:
                w = vadd(w, alloc[i])
        return w

    return n, need, work_for


def count_safe_sequences(state: SystemState) -> int:
    """Number of distinct safe sequences (dynamic programming over finished-sets).

    The Work vector depends only on *which* processes have finished (not their order),
    so the count can be memoised on a bitmask: O(2^n * n * m).
    """
    n, need, work_for = _context(state)
    full = (1 << n) - 1

    @lru_cache(maxsize=None)
    def count(mask: int) -> int:
        if mask == full:
            return 1
        w = work_for(mask)
        return sum(count(mask | 1 << i) for i in range(n)
                   if not mask >> i & 1 and leq(need[i], w))

    return count(0)


def find_all_safe_sequences(state: SystemState, limit: int = 1000) -> List[List[int]]:
    """Enumerate safe sequences (backtracking), stopping after ``limit`` results."""
    n, need, work_for = _context(state)
    full = (1 << n) - 1
    out: List[List[int]] = []

    def dfs(mask: int, path: List[int]) -> None:
        if len(out) >= limit:
            return
        if mask == full:
            out.append(path[:])
            return
        w = work_for(mask)
        for i in range(n):
            if not mask >> i & 1 and leq(need[i], w):
                path.append(i)
                dfs(mask | 1 << i, path)
                path.pop()

    dfs(0, [])
    return out


# ------------------------------------------------------------ resource request
class RequestStatus(Enum):
    GRANTED = "granted"
    MUST_WAIT = "must wait"
    DENIED_UNSAFE = "denied (unsafe)"
    INVALID = "invalid"


@dataclass
class RequestResult:
    status: RequestStatus
    message: str
    safety: Optional[SafetyResult] = None
    new_state: Optional[SystemState] = None


def resource_request(state: SystemState, pid, request: Vector) -> RequestResult:
    """Resource-request algorithm of the Banker's algorithm.

    1. If Request > Need           -> error (process exceeded its declared maximum)
    2. If Request > Available      -> process must wait
    3. Otherwise pretend to allocate and run the safety algorithm; keep the
       allocation only if the resulting state is safe.
    """
    i = state.pid(pid)
    p = state.processes[i]
    if len(request) != state.m or any(v < 0 for v in request):
        return RequestResult(RequestStatus.INVALID,
                             f"request must be {state.m} non-negative integers")
    need = state.need()[i]
    if not leq(request, need):
        return RequestResult(
            RequestStatus.INVALID,
            f"{p} exceeded its maximum claim: request {request} > remaining need {need}")
    if not leq(request, state.available):
        return RequestResult(
            RequestStatus.MUST_WAIT,
            f"{p} must wait: request {request} > available {state.available}")
    trial = state.copy()
    trial.available = vsub(trial.available, request)
    trial.allocation[i] = vadd(trial.allocation[i], request)
    res = safety_algorithm(trial)
    if res.safe:
        order = " -> ".join(state.processes[k] for k in res.sequence)
        return RequestResult(RequestStatus.GRANTED,
                             f"request granted; safe sequence: {order}", res, trial)
    names = ", ".join(state.processes[k] for k in res.stuck)
    return RequestResult(
        RequestStatus.DENIED_UNSAFE,
        f"request denied: granting it leaves an unsafe state (stuck: {names}); {p} must wait",
        res)


# ==========================================================================
# DEADLOCK DETECTION AND RECOVERY
# ==========================================================================

from dataclasses import dataclass
from typing import List



@dataclass
class DetectionStep:
    process: int
    work_before: Vector
    request: Vector
    work_after: Vector


@dataclass
class DetectionResult:
    deadlocked: List[int]
    order: List[int]
    steps: List[DetectionStep]
    final_work: Vector

    @property
    def has_deadlock(self) -> bool:
        return bool(self.deadlocked)


def detect_deadlock(state: SystemState) -> DetectionResult:
    n = state.n
    work = list(state.available)
    finish = [all(v == 0 for v in state.allocation[i]) for i in range(n)]
    order: List[int] = []
    steps: List[DetectionStep] = []
    progress = True
    while progress:
        progress = False
        for i in range(n):
            if not finish[i] and leq(state.request[i], work):
                after = vadd(work, state.allocation[i])
                steps.append(DetectionStep(i, work[:], state.request[i][:], after))
                work = after
                finish[i] = True
                order.append(i)
                progress = True
    dead = [i for i in range(n) if not finish[i]]
    return DetectionResult(dead, order, steps, work)


@dataclass
class VictimOption:
    process: int
    cost: int            # number of resource instances that would be released
    resolves: bool       # does terminating just this process break the deadlock?
    remaining: List[int]  # processes still deadlocked afterwards


def recovery_options(state: SystemState, result: DetectionResult) -> List[VictimOption]:
    """Rank victims for *process termination* recovery (cheapest resolving victim first)."""
    options: List[VictimOption] = []
    for v in result.deadlocked:
        trial = state.copy()
        trial.available = vadd(trial.available, trial.allocation[v])
        trial.allocation[v] = [0] * trial.m
        trial.request[v] = [0] * trial.m
        after = detect_deadlock(trial)
        options.append(VictimOption(v, sum(state.allocation[v]),
                                    not after.has_deadlock, after.deadlocked))
    options.sort(key=lambda o: (not o.resolves, o.cost, o.process))
    return options


# ==========================================================================
# RESOURCE-ALLOCATION GRAPH
# ==========================================================================

from dataclasses import dataclass
from typing import Dict, List, Set



@dataclass(frozen=True)
class Edge:
    src: str
    dst: str
    kind: str          # assignment | request | claim
    count: int = 1


class ResourceAllocationGraph:
    def __init__(self, processes: List[str], resources: List[str],
                 instances: Dict[str, int], edges: List[Edge]):
        self.processes = processes
        self.resources = resources          # node labels, e.g. "R_A"
        self.instances = instances          # label -> total instances
        self.edges = edges

    @property
    def nodes(self) -> List[str]:
        return self.processes + self.resources

    def adjacency(self, include_claim: bool = False) -> Dict[str, List[str]]:
        adj: Dict[str, List[str]] = {n: [] for n in self.nodes}
        for e in self.edges:
            if e.kind == "claim" and not include_claim:
                continue
            adj[e.src].append(e.dst)
        return adj

    def is_single_instance(self) -> bool:
        return all(v == 1 for v in self.instances.values())

    def find_cycles(self, limit: int = 200) -> List[List[str]]:
        """Enumerate elementary cycles (each reported once, starting at its lowest-index node)."""
        adj = self.adjacency()
        order = {n: k for k, n in enumerate(self.nodes)}
        cycles: List[List[str]] = []

        def dfs(start: str, node: str, path: List[str], on_path: Set[str]) -> bool:
            for nxt in adj[node]:
                if order[nxt] < order[start]:
                    continue
                if nxt == start:
                    cycles.append(path[:])
                    if len(cycles) >= limit:
                        return True
                elif nxt not in on_path:
                    path.append(nxt)
                    on_path.add(nxt)
                    if dfs(start, nxt, path, on_path):
                        return True
                    path.pop()
                    on_path.discard(nxt)
            return False

        for s in self.nodes:
            if dfs(s, s, [s], {s}):
                break
        return cycles

    def nodes_on_cycles(self) -> Set[str]:
        return {n for c in self.find_cycles() for n in c}

    def edges_on_cycles(self) -> Set[tuple]:
        out = set()
        for c in self.find_cycles():
            for a, b in zip(c, c[1:] + c[:1]):
                out.add((a, b))
        return out


def resource_label(name: str) -> str:
    return "R_" + name


def build_graph(state: SystemState, include_claim: bool = False) -> ResourceAllocationGraph:
    procs = list(state.processes)
    res = [resource_label(r) for r in state.resources]
    tot = state.totals()
    inst = {res[j]: tot[j] for j in range(state.m)}
    need = state.need()
    edges: List[Edge] = []
    for i, p in enumerate(procs):
        for j in range(state.m):
            if state.allocation[i][j]:
                edges.append(Edge(res[j], p, "assignment", state.allocation[i][j]))
            if state.request[i][j]:
                edges.append(Edge(p, res[j], "request", state.request[i][j]))
            if include_claim and need[i][j] and not state.request[i][j]:
                edges.append(Edge(p, res[j], "claim", need[i][j]))
    return ResourceAllocationGraph(procs, res, inst, edges)


def wait_for_graph(state: SystemState) -> Dict[str, Set[str]]:
    """Collapse the RAG to a wait-for graph: P_i -> P_j if P_i waits for a resource P_j holds."""
    wf: Dict[str, Set[str]] = {p: set() for p in state.processes}
    for i, p in enumerate(state.processes):
        for j in range(state.m):
            if state.request[i][j]:
                for k, q in enumerate(state.processes):
                    if k != i and state.allocation[k][j]:
                        wf[p].add(q)
    return wf


def to_dot(graph: ResourceAllocationGraph, highlight: bool = True) -> str:
    """Graphviz DOT text (render with ``dot -Tpng graph.dot -o graph.png``)."""
    hot_nodes = graph.nodes_on_cycles() if highlight else set()
    hot_edges = graph.edges_on_cycles() if highlight else set()
    lines = ["digraph RAG {", "  rankdir=LR;", '  node [fontname="Helvetica"];']
    for p in graph.processes:
        col = "#ff8fb8" if p in hot_nodes else "#b69cff"
        lines.append(f'  "{p}" [shape=circle, style=filled, fillcolor="{col}"];')
    for r in graph.resources:
        col = "#ff8fb8" if r in hot_nodes else "#5fd6d0"
        lines.append(f'  "{r}" [shape=box, style="rounded,filled", fillcolor="{col}", '
                     f'label="{r}\\n({graph.instances[r]} inst.)"];')
    for e in graph.edges:
        style = {"assignment": "solid", "request": "dashed", "claim": "dotted"}[e.kind]
        color = "red" if (e.src, e.dst) in hot_edges and e.kind != "claim" else "gray30"
        lab = f', label="{e.count}"' if e.count > 1 else ""
        lines.append(f'  "{e.src}" -> "{e.dst}" [style={style}, color={color}{lab}];')
    lines.append("}")
    return "\n".join(lines) + "\n"


def to_ascii(graph: ResourceAllocationGraph) -> str:
    """Plain-text edge list grouped by edge kind."""
    names = {"assignment": "Assignment edges (resource -> process)",
             "request": "Request edges    (process -> resource)",
             "claim": "Claim edges      (process -> resource)"}
    out: List[str] = []
    for kind in ("assignment", "request", "claim"):
        es = [e for e in graph.edges if e.kind == kind]
        if not es:
            continue
        out.append(names[kind])
        for e in es:
            mult = f"  x{e.count}" if e.count > 1 else ""
            out.append(f"  {e.src} -> {e.dst}{mult}")
    return "\n".join(out) if out else "(graph has no edges)"


# ==========================================================================
# COMMAND-LINE INTERFACE
# ==========================================================================

import argparse
import glob
import os
import sys
from typing import List, Optional



# ----------------------------------------------------------------- formatting
def fv(v) -> str:
    return "(" + ", ".join(str(x) for x in v) + ")"


def format_state(s: SystemState) -> str:
    """Pretty ASCII table of the whole system state."""
    cols = s.resources
    head = ["Proc"] + [f"Alloc {c}" for c in cols] + [f"Max {c}" for c in cols] \
        + [f"Need {c}" for c in cols] + [f"Req {c}" for c in cols]
    need = s.need()
    rows = []
    for i, p in enumerate(s.processes):
        rows.append([p] + [str(x) for x in s.allocation[i]] + [str(x) for x in s.max_claim[i]]
                    + [str(x) for x in need[i]] + [str(x) for x in s.request[i]])
    widths = [max(len(head[k]), *(len(r[k]) for r in rows)) for k in range(len(head))]
    line = "+-" + "-+-".join("-" * w for w in widths) + "-+"
    fmt = lambda r: "| " + " | ".join(c.rjust(w) for c, w in zip(r, widths)) + " |"
    out = [f"System state: {s.name}", line, fmt(head), line] + [fmt(r) for r in rows] + [line]
    out.append(f"Available = {fv(s.available)}   Total instances = {fv(s.totals())}")
    return "\n".join(out)


def names(s: SystemState, idx) -> str:
    return ", ".join(s.processes[i] for i in idx) if idx else "none"


# ------------------------------------------------------------------- commands
def cmd_safety(s: SystemState, show_all: bool = False, quiet_state: bool = False) -> int:
    if not quiet_state:
        print(format_state(s))
        print()
    res = safety_algorithm(s)
    print("== Banker's safety algorithm ==")
    print(f"Work = Available = {fv(s.available)}")
    for k, st in enumerate(res.steps, 1):
        print(f"Step {k}: {s.processes[st.process]} can finish  Need {fv(st.need)} <= Work "
              f"{fv(st.work_before)}  ->  Work = {fv(st.work_after)}")
    if res.safe:
        print("RESULT: SAFE state")
        print("Safe sequence: " + " -> ".join(s.processes[i] for i in res.sequence))
        if show_all:
            total = count_safe_sequences(s)
            print(f"Total number of safe sequences: {total}")
            for seq in find_all_safe_sequences(s, limit=50):
                print("  <" + ", ".join(s.processes[i] for i in seq) + ">")
            if total > 50:
                print(f"  ... ({total - 50} more not shown)")
        return 0
    print("RESULT: UNSAFE state (no safe sequence exists)")
    print(f"Processes that cannot finish: {names(s, res.stuck)}  (Work = {fv(res.final_work)})")
    return 1


def cmd_request(s: SystemState, proc: str, vec: List[int], apply_to: Optional[str]) -> int:
    print(f"== Resource request: {proc} requests {fv(vec)} ==")
    r = resource_request(s, proc, vec)
    print(f"STATUS: {r.status.value.upper()}")
    print(r.message)
    if r.status is RequestStatus.GRANTED and apply_to:
        r.new_state.save(apply_to)
        print(f"New state written to {apply_to}")
    return 0 if r.status is RequestStatus.GRANTED else 1


def cmd_detect(s: SystemState) -> int:
    print(format_state(s))
    print()
    d = detect_deadlock(s)
    print("== Deadlock detection ==")
    for k, st in enumerate(d.steps, 1):
        print(f"Step {k}: {s.processes[st.process]} can finish  Request {fv(st.request)} <= Work "
              f"{fv(st.work_before)}  ->  Work = {fv(st.work_after)}")
    g = build_graph(s)
    cycles = g.find_cycles()
    print(f"Cycles in resource-allocation graph: {len(cycles)}")
    for c in cycles:
        print("  " + " -> ".join(c + [c[0]]))
    if not d.has_deadlock:
        print("RESULT: NO deadlock")
        if cycles:
            print("Note: a cycle exists but resources have multiple instances, "
                  "so the cycle is not sufficient for deadlock.")
        return 0
    print(f"RESULT: DEADLOCK detected. Deadlocked processes: {names(s, d.deadlocked)}")
    print("Recovery options (process termination, cheapest resolving victim first):")
    for o in recovery_options(s, d):
        verdict = "resolves deadlock" if o.resolves else f"still deadlocked: {names(s, o.remaining)}"
        print(f"  abort {s.processes[o.process]:<4} releases {o.cost} instance(s) -> {verdict}")
    return 1


def cmd_graph(s: SystemState, dot: Optional[str], claim: bool) -> int:
    g = build_graph(s, include_claim=claim)
    print(f"== Resource-allocation graph ({s.name}) ==")
    print(to_ascii(g))
    wf = wait_for_graph(s)
    print("Wait-for graph:")
    for p, targets in wf.items():
        print(f"  {p} waits for: {', '.join(sorted(targets)) if targets else '-'}")
    if dot:
        with open(dot, "w", encoding="utf-8") as fh:
            fh.write(to_dot(g))
        print(f"DOT file written to {dot}  (render: dot -Tpng {dot} -o graph.png)")
    return 0


def cmd_report(s: SystemState) -> int:
    rc = cmd_safety(s, show_all=True)
    print()
    rc2 = cmd_detect_body(s)
    return max(rc, rc2)


def cmd_detect_body(s: SystemState) -> int:
    d = detect_deadlock(s)
    print("== Deadlock detection ==")
    print("RESULT: " + (f"DEADLOCK among {names(s, d.deadlocked)}" if d.has_deadlock
                        else "NO deadlock"))
    return 1 if d.has_deadlock else 0


def cmd_samples(folder: str) -> int:
    os.makedirs(folder, exist_ok=True)
    for key, d in SAMPLES.items():
        SystemState.from_dict(d).save(os.path.join(folder, key + ".json"))
        print("wrote", os.path.join(folder, key + ".json"))
    return 0


def cmd_demo() -> int:
    for key in SAMPLES:
        s = SystemState.from_dict(SAMPLES[key])
        print("=" * 72)
        cmd_safety(s, show_all=False)
        print()
        cmd_detect_body(s)
    return 0


def cmd_selftest() -> int:
    """Quick built-in correctness checks (the full suite lives in the project's tests/ folder)."""
    checks = []

    def check(name, cond):
        checks.append(cond)
        print(("PASS  " if cond else "FAIL  ") + name)

    tb = SystemState.from_dict(SAMPLES["textbook"])
    r = safety_algorithm(tb)
    check("textbook state is safe with sequence P1,P3,P4,P0,P2", r.safe and r.sequence == [1, 3, 4, 0, 2])
    check("textbook state has 16 safe sequences", count_safe_sequences(tb) == 16)
    brute = sum(1 for p in itertools.permutations(range(tb.n))
                if _valid_order(tb, p))
    check("safe-sequence count equals brute force over 120 permutations", brute == 16)
    check("unsafe sample is unsafe", not safety_algorithm(SystemState.from_dict(SAMPLES["unsafe"])).safe)
    g = resource_request(tb, "P1", [1, 0, 2])
    check("P1 requests (1,0,2): granted", g.status is RequestStatus.GRANTED)
    check("P4 requests (3,3,0) afterwards: must wait",
          resource_request(g.new_state, "P4", [3, 3, 0]).status is RequestStatus.MUST_WAIT)
    check("P0 requests (0,2,0) afterwards: denied (unsafe)",
          resource_request(g.new_state, "P0", [0, 2, 0]).status is RequestStatus.DENIED_UNSAFE)
    check("P1 requests (5,0,0): invalid (above need)",
          resource_request(tb, "P1", [5, 0, 0]).status is RequestStatus.INVALID)
    dl = SystemState.from_dict(SAMPLES["deadlock"])
    check("circular wait: P0,P1,P2 deadlocked", detect_deadlock(dl).deadlocked == [0, 1, 2])
    check("circular wait: exactly one cycle of 6 nodes",
          [len(c) for c in build_graph(dl).find_cycles()] == [6])
    cy = SystemState.from_dict(SAMPLES["cycle"])
    check("multi-instance cycle: cycle exists but no deadlock",
          bool(build_graph(cy).find_cycles()) and not detect_deadlock(cy).has_deadlock)
    check("dining philosophers: all 5 deadlocked",
          len(detect_deadlock(SystemState.from_dict(SAMPLES["philosophers"])).deadlocked) == 5)
    print(f"\n{sum(checks)}/{len(checks)} checks passed")
    return 0 if all(checks) else 1


def _valid_order(s: SystemState, order) -> bool:
    need, work = s.need(), list(s.available)
    for i in order:
        if not leq(need[i], work):
            return False
        work = vadd(work, s.allocation[i])
    return True


# --------------------------------------------------------------------- parser
def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="deadlocklab",
                                description="Deadlock avoidance & detection tool "
                                            "(Banker's algorithm, safe sequences, RAG)")
    sub = p.add_subparsers(dest="cmd")
    a = sub.add_parser("safety", help="run the safety algorithm / find safe sequence(s)")
    a.add_argument("file"); a.add_argument("--all", action="store_true",
                                           help="also count and list every safe sequence")
    a = sub.add_parser("request", help="simulate a resource request with the Banker's algorithm")
    a.add_argument("file"); a.add_argument("--process", required=True)
    a.add_argument("--vector", required=True, nargs="+", type=int)
    a.add_argument("--apply", metavar="OUT.json", help="save the new state if granted")
    a = sub.add_parser("detect", help="detect deadlock using the Request matrix")
    a.add_argument("file")
    a = sub.add_parser("graph", help="print the resource-allocation graph / export DOT")
    a.add_argument("file"); a.add_argument("--dot"); a.add_argument("--claim", action="store_true")
    a = sub.add_parser("report", help="safety + detection summary")
    a.add_argument("file")
    sub.add_parser("demo", help="run every built-in sample")
    sub.add_parser("selftest", help="run built-in correctness checks")
    a = sub.add_parser("samples", help="write the built-in samples as JSON files")
    a.add_argument("folder", nargs="?", default="samples")
    sub.add_parser("web", help="open the web GUI in your browser (default)")
    sub.add_parser("tk", help="open the simple Tkinter window")
    return p


def main(argv: Optional[List[str]] = None) -> int:
    argv = sys.argv[1:] if argv is None else argv
    if argv and argv[0] == "tk":
        if not HAVE_TK:
            print("Tkinter is not installed (Ubuntu: sudo apt install python3-tk).")
            return 2
        launch()
        return 0
    if not argv or argv[0] in ("gui", "web"):
        return launch_web()
    args = build_parser().parse_args(argv)
    try:
        if args.cmd == "demo":
            return cmd_demo()
        if args.cmd == "selftest":
            return cmd_selftest()
        if args.cmd == "samples":
            return cmd_samples(args.folder)
        s = load_state(args.file)
        if args.cmd == "safety":
            return cmd_safety(s, args.all)
        if args.cmd == "request":
            return cmd_request(s, args.process, args.vector, args.apply)
        if args.cmd == "detect":
            return cmd_detect(s)
        if args.cmd == "graph":
            return cmd_graph(s, args.dot, args.claim)
        if args.cmd == "report":
            return cmd_report(s)
    except (OSError, ValueError, KeyError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    build_parser().print_help()
    return 0


# ==========================================================================
# GRAPHICAL INTERFACE (Tkinter, optional)
# ==========================================================================

if HAVE_TK:
    # ------------------------------------------------------------------ palette
    BG, CARD, TX, MU = "#fdf6ff", "#ffffff", "#2b2d57", "#6f7199"
    BLUE, AQUA, LAV, PINK = "#6ea8fe", "#5fd6d0", "#b69cff", "#ff8fb8"
    MINT, PEACH, SUN, RED = "#6fdca6", "#ffb084", "#ffd95e", "#ff4f81"
    PROC_COLORS = [BLUE, LAV, PINK, MINT, PEACH, AQUA, SUN]


    def lighten(hex_color: str, f: float = 0.65) -> str:
        """Blend a #rrggbb colour with white (f = amount of white)."""
        r, g, b = (int(hex_color[k:k + 2], 16) for k in (1, 3, 5))
        r, g, b = (int(c + (255 - c) * f) for c in (r, g, b))
        return f"#{r:02x}{g:02x}{b:02x}"


    def lerp(c1: str, c2: str, t: float) -> str:
        a = [int(c1[k:k + 2], 16) for k in (1, 3, 5)]
        b = [int(c2[k:k + 2], 16) for k in (1, 3, 5)]
        return "#" + "".join(f"{int(x + (y - x) * t):02x}" for x, y in zip(a, b))


    def fv(v) -> str:
        return "(" + ", ".join(str(x) for x in v) + ")"


    class App(tk.Tk):
        def __init__(self):
            super().__init__()
            self.title("DeadlockLab - Deadlock Avoidance & Detection Tool")
            self.geometry("1320x820")
            self.minsize(1120, 720)
            self.configure(bg=BG)
            fams = set(tkfont.families())
            self.ff = next((f for f in ("Segoe UI", "Helvetica Neue", "DejaVu Sans", "Arial")
                            if f in fams), "TkDefaultFont")
            self.f_n = (self.ff, 10)
            self.f_b = (self.ff, 10, "bold")
            self.f_m = ("Consolas" if "Consolas" in fams else "DejaVu Sans Mono", 10)
            self.samples = {d["name"]: d for d in SAMPLES.values()}
            self.sys = SystemState.from_dict(next(iter(SAMPLES.values())))
            self.vars = {}
            self.entries = {}
            self.need_labels = {}
            self._pending = False
            self._style()
            self._header()
            body = tk.Frame(self, bg=BG)
            body.pack(fill="both", expand=True, padx=16, pady=(4, 16))
            body.columnconfigure(0, weight=5, uniform="c")
            body.columnconfigure(1, weight=6, uniform="c")
            body.rowconfigure(0, weight=1)
            self._left(body)
            self._right(body)
            self.rebuild_matrix()

        # ---------------------------------------------------------------- styling
        def _style(self):
            st = ttk.Style(self)
            st.theme_use("clam")
            st.configure("TNotebook", background=BG, borderwidth=0)
            st.configure("TNotebook.Tab", padding=(16, 8), font=self.f_b, background=lighten(LAV, .7),
                         foreground=TX, borderwidth=0)
            st.map("TNotebook.Tab", background=[("selected", LAV)], foreground=[("selected", TX)])
            st.configure("TCombobox", fieldbackground=CARD, padding=4)

        def _btn(self, parent, text, color, cmd, **kw):
            b = tk.Button(parent, text=text, command=cmd, bg=color, fg=TX, activebackground=lighten(color, .3),
                          relief="flat", bd=0, padx=12, pady=6, font=self.f_b, cursor="hand2", **kw)
            return b

        def _card(self, parent, accent):
            outer = tk.Frame(parent, bg=accent)
            inner = tk.Frame(outer, bg=CARD)
            inner.pack(fill="both", expand=True, pady=(5, 0))
            return outer, inner

        # ----------------------------------------------------------------- header
        def _header(self):
            cv = tk.Canvas(self, height=84, highlightthickness=0, bg=BG)
            cv.pack(fill="x", padx=16, pady=14)
            self.banner = cv

            def draw(_e=None):
                cv.delete("bg")
                w = max(cv.winfo_width(), 600)
                for x in range(0, w, 4):
                    t = x / w
                    col = lerp(BLUE, LAV, t * 2) if t < .5 else lerp(LAV, PINK, (t - .5) * 2)
                    cv.create_rectangle(x, 0, x + 4, 84, fill=col, outline=col, tags="bg")
                cv.tag_lower("bg")
            cv.bind("<Configure>", draw)
            cv.create_text(28, 30, text="DeadlockLab", anchor="w", font=(self.ff, 24, "bold"), fill=TX)
            cv.create_text(30, 62, anchor="w", font=(self.ff, 10), fill=TX,
                           text="Banker's algorithm  -  safe-sequence finder  -  resource-allocation graph  -  deadlock detection")
            self.pill1 = tk.Label(cv, font=self.f_b, padx=14, pady=5)
            self.pill2 = tk.Label(cv, font=self.f_b, padx=14, pady=5)
            cv.create_window(-170, 42, window=self.pill1, anchor="e", tags="p1")
            cv.create_window(-20, 42, window=self.pill2, anchor="e", tags="p2")

            def place(_e=None):
                w = cv.winfo_width()
                cv.coords("p2", w - 20, 42)
                cv.coords("p1", w - 20 - self.pill2.winfo_reqwidth() - 12, 42)
            self._place = place
            cv.bind("<Configure>", lambda e: (draw(), place()))

        # -------------------------------------------------------------- left card
        def _left(self, body):
            outer, card = self._card(body, BLUE)
            outer.grid(row=0, column=0, sticky="nsew", padx=(0, 8))
            top = tk.Frame(card, bg=CARD)
            top.pack(fill="x", padx=14, pady=(12, 4))
            tk.Label(top, text="SYSTEM STATE", bg=CARD, fg=MU, font=self.f_b).pack(side="left")
            self.preset = ttk.Combobox(top, values=list(self.samples), state="readonly", width=34)
            self.preset.pack(side="right")
            if self.sys.name in self.samples:
                self.preset.set(self.sys.name)
            self.preset.bind("<<ComboboxSelected>>", lambda e: self.load_dict(self.samples[self.preset.get()]))
            for group in ((("+ Process", MINT, self.add_p), ("- Process", PINK, self.rem_p),
                            ("+ Resource", MINT, self.add_r), ("- Resource", PINK, self.rem_r)),
                           (("Open file...", SUN, self.open_file), ("Save file...", PEACH, self.save_file))):
                bar = tk.Frame(card, bg=CARD)
                bar.pack(fill="x", padx=14, pady=3)
                for text, col, cmd in group:
                    self._btn(bar, text, col, cmd).pack(side="left", padx=(0, 6))
            self.mx = tk.Frame(card, bg=CARD)
            self.mx.pack(fill="both", expand=True, padx=14, pady=8)
            tk.Label(card, bg=CARD, fg=MU, font=(self.ff, 9), justify="left", wraplength=520,
                     text="Need = Max - Allocation (calculated).  Request = what a process is currently "
                          "blocked on; it is used by deadlock detection and the graph.").pack(
                anchor="w", padx=14, pady=(0, 12))

        def rebuild_matrix(self):
            for w in self.mx.winfo_children():
                w.destroy()
            s = self.sys
            self.vars, self.entries, self.need_labels = {}, {}, {}
            groups = [("Allocation", "alloc", BLUE), ("Max", "max", LAV), ("Request", "req", PEACH),
                      ("Need", "need", MINT)]
            col = 1
            for title, _k, color in groups:
                tk.Label(self.mx, text=title, bg=color, fg=TX, font=self.f_b, pady=3).grid(
                    row=0, column=col, columnspan=s.m, sticky="ew", padx=2, pady=(0, 2))
                for j, r in enumerate(s.resources):
                    tk.Label(self.mx, text=r, bg=CARD, fg=MU, font=self.f_b).grid(row=1, column=col + j)
                col += s.m
            data = {"alloc": s.allocation, "max": s.max_claim, "req": s.request}
            for i, p in enumerate(s.processes):
                tk.Label(self.mx, text=f" {p} ", bg=PROC_COLORS[i % 7], fg=TX, font=self.f_b).grid(
                    row=2 + i, column=0, sticky="w", padx=(0, 6), pady=2)
                col = 1
                for _t, key, color in groups:
                    for j in range(s.m):
                        if key == "need":
                            lb = tk.Label(self.mx, width=3, bg=lighten(MINT, .6), fg=TX, font=self.f_b)
                            lb.grid(row=2 + i, column=col + j, padx=2, pady=2)
                            self.need_labels[(i, j)] = lb
                        else:
                            v = tk.StringVar(value=str(data[key][i][j]))
                            v.trace_add("write", lambda *_a: self.on_edit())
                            e = tk.Entry(self.mx, textvariable=v, width=3, justify="center", relief="flat",
                                         bg=lighten(color, .6), fg=TX, font=self.f_b, highlightthickness=1,
                                         highlightbackground=lighten(color, .2), highlightcolor=color,
                                         insertbackground=TX)
                            e.grid(row=2 + i, column=col + j, padx=2, pady=2, ipady=3)
                            self.vars[(key, i, j)] = v
                            self.entries[(key, i, j)] = e
                    col += s.m
            row = 2 + s.n
            tk.Label(self.mx, text="Available", bg=AQUA, fg=TX, font=self.f_b, padx=6).grid(
                row=row, column=0, sticky="w", pady=(10, 0))
            for j in range(s.m):
                v = tk.StringVar(value=str(s.available[j]))
                v.trace_add("write", lambda *_a: self.on_edit())
                e = tk.Entry(self.mx, textvariable=v, width=3, justify="center", relief="flat",
                             bg=lighten(AQUA, .6), fg=TX, font=self.f_b, highlightthickness=1,
                             highlightbackground=AQUA, highlightcolor=AQUA)
                e.grid(row=row, column=1 + j, padx=2, pady=(10, 0), ipady=3)
                self.vars[("avail", 0, j)] = v
            self._build_request_inputs()
            self.refresh()

        # ------------------------------------------------------------- right side
        def _right(self, body):
            outer, card = self._card(body, MINT)
            outer.grid(row=0, column=1, sticky="nsew", padx=(8, 0))
            nb = ttk.Notebook(card)
            nb.pack(fill="both", expand=True, padx=10, pady=10)
            self.tab_safe, self.tab_req = tk.Frame(nb, bg=CARD), tk.Frame(nb, bg=CARD)
            self.tab_rag, self.tab_det = tk.Frame(nb, bg=CARD), tk.Frame(nb, bg=CARD)
            for t, name in ((self.tab_safe, "Safe sequence"), (self.tab_req, "Request simulator"),
                            (self.tab_rag, "Allocation graph"), (self.tab_det, "Detection")):
                nb.add(t, text=name)
            # --- safe sequence
            self.safe_msg = tk.Label(self.tab_safe, font=self.f_b, anchor="w", padx=12, pady=8)
            self.safe_msg.pack(fill="x", padx=10, pady=(10, 6))
            self.chips = tk.Frame(self.tab_safe, bg=CARD)
            self.chips.pack(fill="x", padx=10, pady=4)
            row = tk.Frame(self.tab_safe, bg=CARD)
            row.pack(fill="x", padx=10, pady=4)
            self._btn(row, "List all safe sequences", LAV, self.show_all_sequences).pack(side="left")
            self.safe_text = self._text(self.tab_safe)
            # --- request simulator
            tk.Label(self.tab_req, text="Pretend a process asks for resources:", bg=CARD, fg=MU,
                     font=self.f_b).pack(anchor="w", padx=14, pady=(14, 6))
            self.rq_row = tk.Frame(self.tab_req, bg=CARD)
            self.rq_row.pack(fill="x", padx=14)
            btns = tk.Frame(self.tab_req, bg=CARD)
            btns.pack(fill="x", padx=14, pady=10)
            self._btn(btns, "Run Banker's check", BLUE, self.check_request).pack(side="left")
            self.grant_btn = self._btn(btns, "Grant request", MINT, self.grant_request)
            self.grant_btn.pack(side="left", padx=8)
            self.grant_btn.config(state="disabled")
            self.rq_msg = tk.Label(self.tab_req, anchor="w", justify="left", wraplength=560, font=self.f_n,
                                   padx=12, pady=10, bg=CARD)
            self.rq_msg.pack(fill="x", padx=14, pady=6)
            self.pending = None
            # --- graph
            bar = tk.Frame(self.tab_rag, bg=CARD)
            bar.pack(fill="x", padx=10, pady=(10, 0))
            self.claim = tk.BooleanVar(value=False)
            tk.Checkbutton(bar, text="show max-claim edges", variable=self.claim, bg=CARD, fg=MU,
                           font=self.f_n, command=self.draw_graph, activebackground=CARD).pack(side="left")
            self.cv = tk.Canvas(self.tab_rag, bg=lighten(BLUE, .88), highlightthickness=0)
            self.cv.pack(fill="both", expand=True, padx=10, pady=6)
            self.cv.bind("<Configure>", lambda e: self.draw_graph())
            leg = tk.Frame(self.tab_rag, bg=CARD)
            leg.pack(fill="x", padx=10)
            for txt, col in (("assignment R->P", BLUE), ("request P->R (dashed)", PEACH),
                             ("claim (dotted)", MU), ("cycle", RED)):
                tk.Label(leg, text="\u25A0 " + txt, bg=CARD, fg=col, font=self.f_b).pack(side="left", padx=8)
            self.cyc_msg = tk.Label(self.tab_rag, anchor="w", justify="left", wraplength=560, font=self.f_n,
                                    padx=12, pady=8)
            self.cyc_msg.pack(fill="x", padx=10, pady=8)
            # --- detection
            self.det_msg = tk.Label(self.tab_det, font=self.f_b, anchor="w", padx=12, pady=8)
            self.det_msg.pack(fill="x", padx=10, pady=10)
            self.det_text = self._text(self.tab_det)

        def _text(self, parent):
            t = tk.Text(parent, wrap="word", font=self.f_m, bg=lighten(LAV, .9), fg=TX, relief="flat",
                        padx=12, pady=10, height=10)
            t.pack(fill="both", expand=True, padx=10, pady=(4, 10))
            t.tag_config("h", font=(self.f_m[0], 10, "bold"), foreground=TX)
            t.tag_config("ok", background=lighten(MINT, .5))
            t.tag_config("bad", background=lighten(PINK, .5))
            return t

        # ------------------------------------------------------------- state sync
        def on_edit(self):
            if not self._pending:
                self._pending = True
                self.after_idle(self.refresh)

        def _read(self, key, i, j):
            try:
                return max(0, int(self.vars[(key, i, j)].get()))
            except (ValueError, KeyError):
                return 0

        def sync(self):
            s = self.sys
            for i in range(s.n):
                for j in range(s.m):
                    s.allocation[i][j] = self._read("alloc", i, j)
                    s.max_claim[i][j] = self._read("max", i, j)
                    s.request[i][j] = self._read("req", i, j)
            for j in range(s.m):
                s.available[j] = self._read("avail", 0, j)

        def refresh(self):
            self._pending = False
            if not self.vars:
                return
            self.sync()
            s = self.sys
            need = s.need()
            for (i, j), lb in self.need_labels.items():
                lb.config(text=str(need[i][j]))
            for i in range(s.n):
                for j in range(s.m):
                    bad = s.allocation[i][j] > s.max_claim[i][j]
                    self.entries[("alloc", i, j)].config(bg=lighten(PINK, .4) if bad else lighten(BLUE, .6))
            sr = safety_algorithm(s)
            dr = detect_deadlock(s)
            self.pill1.config(text="\u2714 Safe state" if sr.safe else "\u2716 Unsafe state",
                              bg=lighten(MINT, .3) if sr.safe else lighten(PINK, .3), fg=TX)
            self.pill2.config(text="\u2714 No deadlock" if not dr.has_deadlock else "\u2620 Deadlock detected",
                              bg=lighten(MINT, .3) if not dr.has_deadlock else lighten(PINK, .3), fg=TX)
            self._place()
            self.show_safe(sr)
            self.show_detection(dr)
            self.draw_graph()

        # --------------------------------------------------------------- safe tab
        def show_safe(self, sr):
            s = self.sys
            for w in self.chips.winfo_children():
                w.destroy()
            if sr.safe:
                self.safe_msg.config(text="SAFE - every process can run to completion in some order.",
                                     bg=lighten(MINT, .5), fg=TX)
                for k, i in enumerate(sr.sequence):
                    if k:
                        tk.Label(self.chips, text="\u2192", bg=CARD, fg=MU, font=(self.ff, 14)).pack(side="left")
                    tk.Label(self.chips, text=s.processes[i], bg=PROC_COLORS[i % 7], fg=TX, font=self.f_b,
                             padx=14, pady=5).pack(side="left", padx=3)
            else:
                self.safe_msg.config(text="UNSAFE - no safe sequence exists; deadlock is possible.",
                                     bg=lighten(PINK, .5), fg=TX)
            t = self.safe_text
            t.delete("1.0", "end")
            t.insert("end", f"Work = Available = {fv(s.available)}\n\n", "h")
            for k, st in enumerate(sr.steps, 1):
                t.insert("end", f"Step {k}: {s.processes[st.process]} finishes\n", "h")
                t.insert("end", f"   Need {fv(st.need)} <= Work {fv(st.work_before)}\n"
                                f"   Work = {fv(st.work_before)} + Alloc = {fv(st.work_after)}\n")
            if not sr.safe:
                names = ", ".join(s.processes[i] for i in sr.stuck)
                t.insert("end", f"\nStuck: {names} (Work = {fv(sr.final_work)})\n", "bad")

        def show_all_sequences(self):
            s = self.sys
            if s.n > 20:
                messagebox.showinfo("Too many processes", "Enumeration supports at most 20 processes.")
                return
            total = count_safe_sequences(s)
            t = self.safe_text
            t.insert("end", f"\nTotal safe sequences: {total}\n", "ok" if total else "bad")
            for seq in find_all_safe_sequences(s, limit=40):
                t.insert("end", "  <" + ", ".join(s.processes[i] for i in seq) + ">\n")
            if total > 40:
                t.insert("end", f"  ... {total - 40} more\n")
            t.see("end")

        # ------------------------------------------------------ request simulator
        def _build_request_inputs(self):
            for w in self.rq_row.winfo_children():
                w.destroy()
            s = self.sys
            self.rq_proc = ttk.Combobox(self.rq_row, values=s.processes, state="readonly", width=6)
            self.rq_proc.current(0)
            self.rq_proc.pack(side="left", padx=(0, 12))
            self.rq_vars = []
            for j, r in enumerate(s.resources):
                tk.Label(self.rq_row, text=r, bg=CARD, fg=MU, font=self.f_b).pack(side="left")
                v = tk.StringVar(value="0")
                tk.Entry(self.rq_row, textvariable=v, width=3, justify="center", relief="flat",
                         bg=lighten(SUN, .6), font=self.f_b).pack(side="left", padx=(2, 10), ipady=3)
                self.rq_vars.append(v)
            self.pending = None
            if hasattr(self, "grant_btn"):
                self.grant_btn.config(state="disabled")

        def check_request(self):
            s = self.sys
            try:
                vec = [max(0, int(v.get())) for v in self.rq_vars]
            except ValueError:
                messagebox.showerror("Invalid request", "Enter whole numbers only.")
                return
            r = resource_request(s, self.rq_proc.get(), vec)
            colors = {RequestStatus.GRANTED: MINT, RequestStatus.MUST_WAIT: SUN,
                      RequestStatus.DENIED_UNSAFE: PINK, RequestStatus.INVALID: PINK}
            self.rq_msg.config(text=f"{r.status.value.upper()}\n{r.message}", bg=lighten(colors[r.status], .5))
            self.pending = (self.rq_proc.get(), vec) if r.status is RequestStatus.GRANTED else None
            self.grant_btn.config(state="normal" if self.pending else "disabled")

        def grant_request(self):
            if not self.pending:
                return
            res = resource_request(self.sys, *self.pending)
            if res.new_state:
                self.sys = res.new_state
                self.rebuild_matrix()
                self.rq_msg.config(text="GRANTED - state updated.", bg=lighten(MINT, .5))

        # ------------------------------------------------------------------ graph
        def draw_graph(self):
            cv = self.cv
            cv.delete("all")
            W, H = max(cv.winfo_width(), 300), max(cv.winfo_height(), 240)
            s = self.sys
            g = build_graph(s, include_claim=self.claim.get())
            hot_e, hot_n = g.edges_on_cycles(), g.nodes_on_cycles()
            dead = {s.processes[i] for i in detect_deadlock(s).deadlocked}
            pos = {}
            for i, p in enumerate(s.processes):
                pos[p] = (W * (i + 1) / (s.n + 1), 70, 26, 26, PROC_COLORS[i % 7])
            for j, r in enumerate(g.resources):
                hw = max(36, (14 + min(g.instances[r], 12) * 16) / 2)
                pos[r] = (W * (j + 1) / (s.m + 1), H - 70, hw, 26, PROC_COLORS[(j + 3) % 7])
            for e in g.edges:
                a, b = pos[e.src], pos[e.dst]
                dx, dy = b[0] - a[0], b[1] - a[1]
                d = math.hypot(dx, dy) or 1
                ux, uy = dx / d, dy / d
                ta = min(a[2] / abs(ux or 1e-9), a[3] / abs(uy or 1e-9), d * .4) + 2
                tb = min(b[2] / abs(ux or 1e-9), b[3] / abs(uy or 1e-9), d * .4) + 6
                x1, y1, x2, y2 = a[0] + ux * ta, a[1] + uy * ta, b[0] - ux * tb, b[1] - uy * tb
                sign = {"assignment": 1, "request": -1, "claim": 0}[e.kind]
                if e.kind != "claim":                       # canonical perpendicular (process -> resource)
                    pr, rs = (a, b) if e.src in s.processes else (b, a)
                    px, py = rs[1] - pr[1], pr[0] - rs[0]
                    pl = math.hypot(px, py) or 1
                    off = 34 * sign
                    cx, cy = (a[0] + b[0]) / 2 + px / pl * off, (a[1] + b[1]) / 2 + py / pl * off
                else:
                    cx, cy = (a[0] + b[0]) / 2, (a[1] + b[1]) / 2
                hot = (e.src, e.dst) in hot_e and e.kind != "claim"
                col = RED if hot else {"assignment": BLUE, "request": PEACH, "claim": MU}[e.kind]
                cv.create_line(x1, y1, cx, cy, x2, y2, smooth=True, fill=col, width=3 if hot else 2,
                               arrow="last", arrowshape=(11, 13, 5), dash=(6, 4) if e.kind == "request"
                               else (2, 4) if e.kind == "claim" else ())
                if e.count > 1:
                    cv.create_text((x1 + x2) / 2 + (cx - (x1 + x2) / 2) / 2,
                                   (y1 + y2) / 2 + (cy - (y1 + y2) / 2) / 2 - 8, text=f"x{e.count}",
                                   font=self.f_b, fill=TX)
            for p in s.processes:
                x, y, _w, _h, col = pos[p]
                bad = p in dead
                cv.create_oval(x - 26, y - 26, x + 26, y + 26, fill=lighten(RED if bad else col, .45),
                               outline=RED if bad else col, width=3)
                cv.create_text(x, y, text=p, font=(self.ff, 11, "bold"), fill=TX)
            used = {r: sum(s.allocation[i][j] for i in range(s.n)) for j, r in enumerate(g.resources)}
            for r in g.resources:
                x, y, hw, hh, col = pos[r]
                outline = RED if (r in hot_n and dead) else col
                pts = [x - hw + 10, y - hh, x + hw - 10, y - hh, x + hw, y - hh, x + hw, y - hh + 10,
                       x + hw, y + hh - 10, x + hw, y + hh, x + hw - 10, y + hh, x - hw + 10, y + hh,
                       x - hw, y + hh, x - hw, y + hh - 10, x - hw, y - hh + 10, x - hw, y - hh]
                cv.create_polygon(pts, smooth=True, fill=lighten(col, .55), outline=outline, width=3)
                tot = min(g.instances[r], 12)
                for k in range(tot):
                    cx = x - (tot - 1) * 8 + k * 16
                    cv.create_oval(cx - 5.5, y - 5.5, cx + 5.5, y + 5.5, outline=col, width=2,
                                   fill=col if k < used[r] else "")
                cv.create_text(x, y + hh + 14, text=f"{r} ({g.instances[r]})", font=self.f_b, fill=TX)
            cycles = g.find_cycles()
            if cycles:
                txt = ("Cycle found: " + " -> ".join(cycles[0] + [cycles[0][0]]) + ". ")
                if dead:
                    txt += "Processes cannot proceed - this is a DEADLOCK."
                    bg = lighten(PINK, .5)
                else:
                    txt += "Multiple instances: a cycle is necessary but not sufficient - no deadlock here."
                    bg = lighten(SUN, .5)
            else:
                txt, bg = "No cycle in the graph - no deadlock is possible in this state.", lighten(MINT, .5)
            self.cyc_msg.config(text=txt, bg=bg, fg=TX)

        # -------------------------------------------------------------- detection
        def show_detection(self, dr):
            s = self.sys
            t = self.det_text
            t.delete("1.0", "end")
            if dr.has_deadlock:
                names = ", ".join(s.processes[i] for i in dr.deadlocked)
                self.det_msg.config(text=f"DEADLOCK: {names}", bg=lighten(PINK, .5), fg=TX)
            else:
                self.det_msg.config(text="NO DEADLOCK - all processes can finish.", bg=lighten(MINT, .5), fg=TX)
            t.insert("end", f"Work = Available = {fv(s.available)}\n\n", "h")
            for k, st in enumerate(dr.steps, 1):
                t.insert("end", f"Step {k}: {s.processes[st.process]} can finish; Request {fv(st.request)} "
                                f"<= Work {fv(st.work_before)} -> Work {fv(st.work_after)}\n")
            if dr.has_deadlock:
                t.insert("end", "\nRecovery options (abort one process):\n", "h")
                for o in recovery_options(s, dr):
                    msg = "resolves the deadlock" if o.resolves else \
                        "still deadlocked: " + ", ".join(s.processes[i] for i in o.remaining)
                    t.insert("end", f"  abort {s.processes[o.process]:<5} frees {o.cost} instance(s) -> {msg}\n",
                             "ok" if o.resolves else "")
            wf = wait_for_graph(s)
            t.insert("end", "\nWait-for graph:\n", "h")
            for p, tg in wf.items():
                t.insert("end", f"  {p} waits for: {', '.join(sorted(tg)) if tg else '-'}\n")

        # ---------------------------------------------------------- state editing
        def load_dict(self, d):
            self.sys = SystemState.from_dict(d)
            self.preset.set(self.sys.name if self.sys.name in self.samples else "")
            self.rebuild_matrix()

        def load_path(self, path):
            try:
                self.sys = SystemState.load(path)
            except Exception as exc:
                messagebox.showerror("Cannot load file", str(exc))
                return
            self.preset.set(self.sys.name if self.sys.name in self.samples else "")
            self.rebuild_matrix()

        def open_file(self):
            p = filedialog.askopenfilename(filetypes=[("JSON state", "*.json")])
            if p:
                self.load_path(p)

        def save_file(self):
            self.sync()
            p = filedialog.asksaveasfilename(defaultextension=".json", filetypes=[("JSON state", "*.json")])
            if p:
                self.sys.save(p)

        def add_p(self):
            self.sync()
            s = self.sys
            if s.n < 8:
                s.processes.append(f"P{s.n}")
                for mat in (s.allocation, s.max_claim, s.request):
                    mat.append([0] * s.m)
                self.rebuild_matrix()

        def rem_p(self):
            self.sync()
            s = self.sys
            if s.n > 1:
                s.processes.pop()
                for mat in (s.allocation, s.max_claim, s.request):
                    mat.pop()
                self.rebuild_matrix()

        def add_r(self):
            self.sync()
            s = self.sys
            if s.m < 6:
                s.resources.append(chr(65 + s.m))
                for mat in (s.allocation, s.max_claim, s.request):
                    for row in mat:
                        row.append(0)
                s.available.append(0)
                self.rebuild_matrix()

        def rem_r(self):
            self.sync()
            s = self.sys
            if s.m > 1:
                s.resources.pop()
                for mat in (s.allocation, s.max_claim, s.request):
                    for row in mat:
                        row.pop()
                s.available.pop()
                self.rebuild_matrix()


    def launch() -> None:
        App().mainloop()


# ==========================================================================
# WEB INTERFACE: Python backend + browser front end
# ==========================================================================

WEB_HTML = r'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>DeadlockLab – Banker’s Algorithm & Resource-Allocation Graph</title>
<style>
:root{--bg:#fdf6ff;--bg2:#eef0ff;--card:rgba(255,255,255,.88);--bd:rgba(140,120,210,.25);--tx:#2b2d57;--mu:#6f7199;--ac:#6ea8fe;--ac2:#5fd6d0;--lav:#b69cff;--pink:#ff8fb8;--mint:#6fdca6;--peach:#ffb084;--sun:#ffd95e;--ok:#6fdca6;--bad:#ff8fb8;--warn:#ffb084;--inp:rgba(255,255,255,.95);color-scheme:light;box-sizing:border-box;padding-top:env(safe-area-inset-top,0px);padding-bottom:env(safe-area-inset-bottom,0px)}
@media(prefers-color-scheme:light){:root:not([data-theme="dark"]){--bg:#fdf6ff;--bg2:#eef0ff;--card:rgba(255,255,255,.88);--bd:rgba(140,120,210,.25);--tx:#2b2d57;--mu:#6f7199;--ac:#6ea8fe;--ac2:#5fd6d0;--lav:#b69cff;--pink:#ff8fb8;--mint:#6fdca6;--peach:#ffb084;--sun:#ffd95e;--ok:#6fdca6;--bad:#ff8fb8;--warn:#ffb084;--inp:rgba(255,255,255,.95);color-scheme:light}}
:root[data-theme="light"]{--bg:#fdf6ff;--bg2:#eef0ff;--card:rgba(255,255,255,.88);--bd:rgba(140,120,210,.25);--tx:#2b2d57;--mu:#6f7199;--ac:#6ea8fe;--ac2:#5fd6d0;--lav:#b69cff;--pink:#ff8fb8;--mint:#6fdca6;--peach:#ffb084;--sun:#ffd95e;--ok:#6fdca6;--bad:#ff8fb8;--warn:#ffb084;--inp:rgba(255,255,255,.95);color-scheme:light}
:root[data-theme="dark"]{--bg:#1c1637;--bg2:#2d2557;--card:rgba(255,255,255,.08);--bd:rgba(210,190,255,.25);--tx:#f6f2ff;--mu:#b9b0e0;--ac:#7fb2ff;--ac2:#6fe3dc;--lav:#c3a6ff;--pink:#ff9cc7;--mint:#8ff0bb;--peach:#ffb98c;--sun:#ffe27a;--ok:#8ff0bb;--bad:#ff9cc7;--warn:#ffb98c;--inp:rgba(15,10,45,.5);color-scheme:dark}
html{scroll-padding-top:env(safe-area-inset-top,0px)}
*{box-sizing:border-box}
body{margin:0;min-height:100vh;font:15px/1.5 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;color:var(--tx);background:radial-gradient(700px 480px at 0% 0%,color-mix(in srgb,var(--pink) 42%,transparent),transparent),radial-gradient(700px 480px at 100% 0%,color-mix(in srgb,var(--ac) 42%,transparent),transparent),radial-gradient(700px 500px at 0% 100%,color-mix(in srgb,var(--mint) 38%,transparent),transparent),radial-gradient(700px 500px at 100% 100%,color-mix(in srgb,var(--peach) 38%,transparent),transparent),var(--bg);background-attachment:fixed}
.wrap{max-width:1280px;margin:auto;padding:22px 18px 40px}
header{display:flex;flex-wrap:wrap;gap:14px;align-items:center;justify-content:space-between;margin-bottom:18px}
h1{margin:0;font-size:28px;letter-spacing:-.5px;background:linear-gradient(90deg,var(--ac2),var(--ac),var(--lav),var(--pink));-webkit-background-clip:text;background-clip:text;color:transparent}
.sub{color:var(--mu);font-size:13px;margin-top:2px}
.card{background:linear-gradient(90deg,var(--ac),var(--lav),var(--pink)) top/100% 6px no-repeat,var(--card);border:1px solid var(--bd);border-radius:18px;padding:18px;backdrop-filter:blur(14px);box-shadow:0 10px 40px rgba(0,0,0,.18)}
.card h2{margin:0 0 12px;font-size:13px;text-transform:uppercase;letter-spacing:1.4px;color:var(--mu)}
.grid{display:grid;grid-template-columns:minmax(0,1fr);gap:18px}
@media(min-width:1050px){.grid{grid-template-columns:minmax(0,1.05fr) minmax(0,1fr)}}
button,select{font:inherit;color:var(--tx);background:var(--card);border:1px solid var(--bd);border-radius:10px;padding:7px 12px;cursor:pointer;transition:.15s}
button:hover:not(:disabled){border-color:var(--ac);transform:translateY(-1px)}
button:disabled{opacity:.4;cursor:not-allowed}
button.pri{background:linear-gradient(135deg,var(--ac),var(--lav),var(--pink));border:0;color:#fff;font-weight:700;text-shadow:0 1px 2px rgba(40,30,100,.35)}
.row{display:flex;flex-wrap:wrap;gap:8px;align-items:center}
.tw{overflow-x:auto}
table{border-collapse:separate;border-spacing:0 4px;width:100%;text-align:center}
th{font-size:12px;color:var(--mu);font-weight:600;padding:2px 4px}
th.g{background:color-mix(in srgb,var(--ac) 55%,transparent);color:var(--tx);border-radius:8px;padding:4px}
th.g.b{background:color-mix(in srgb,var(--lav) 60%,transparent)}th.g.c{background:color-mix(in srgb,var(--peach) 60%,transparent)}th.g.d{background:color-mix(in srgb,var(--mint) 60%,transparent)}
td{padding:0 2px}
td.pn{font-weight:700;text-align:left;padding-right:8px;white-space:nowrap}
input[type=number]{width:46px;text-align:center;font:inherit;color:var(--tx);background:var(--inp);border:1px solid var(--bd);border-radius:8px;padding:5px 0}
input:focus{outline:2px solid var(--ac);border-color:transparent}
input[data-k=alloc]{background:color-mix(in srgb,var(--ac) 38%,var(--inp));border-color:color-mix(in srgb,var(--ac) 55%,transparent)}
input[data-k=max]{background:color-mix(in srgb,var(--lav) 40%,var(--inp));border-color:color-mix(in srgb,var(--lav) 60%,transparent)}
input[data-k=req]{background:color-mix(in srgb,var(--peach) 42%,var(--inp));border-color:color-mix(in srgb,var(--peach) 65%,transparent)}
input[data-k=avail]{background:color-mix(in srgb,var(--ac2) 40%,var(--inp));border-color:color-mix(in srgb,var(--ac2) 60%,transparent)}
td.need{font-weight:700;background:color-mix(in srgb,var(--mint) 35%,transparent);border-radius:8px}
.pp{display:inline-block;padding:3px 13px;border-radius:99px;color:#2b2d57}
tr.dl .pp{outline:3px solid var(--bad);outline-offset:1px}
#aP,#aR{background:color-mix(in srgb,var(--mint) 55%,var(--card));color:var(--tx)}#rP,#rR{background:color-mix(in srgb,var(--pink) 55%,var(--card));color:var(--tx)}#clr{background:color-mix(in srgb,var(--peach) 55%,var(--card));color:var(--tx)}#th{background:color-mix(in srgb,var(--lav) 55%,var(--card));color:var(--tx)}#pre{background:color-mix(in srgb,var(--sun) 45%,var(--card))}#gr{background:color-mix(in srgb,var(--mint) 55%,var(--card))}
tr.bad input{border-color:var(--bad)}
tr.dl td.pn{color:var(--bad)}
.pill{display:inline-flex;gap:6px;align-items:center;padding:6px 14px;border-radius:99px;font-weight:700;font-size:13px;border:1px solid}
.pill.ok{color:var(--tx);background:color-mix(in srgb,var(--mint) 30%,transparent);border-color:var(--mint)}
.pill.bad{color:var(--tx);background:color-mix(in srgb,var(--pink) 30%,transparent);border-color:var(--pink)}
.tabs{display:flex;gap:6px;margin-bottom:14px;flex-wrap:wrap}
.tabs button.on{background:var(--ac);border-color:var(--ac);color:#10224a;font-weight:700}
.tabs button[data-t="1"].on{background:var(--lav);border-color:var(--lav)}.tabs button[data-t="2"].on{background:var(--ac2);border-color:var(--ac2)}.tabs button[data-t="3"].on{background:var(--pink);border-color:var(--pink)}
.panel{display:none}.panel.on{display:block}
.seq{display:flex;flex-wrap:wrap;align-items:center;gap:8px;margin:6px 0 14px}
.chip{padding:6px 14px;border-radius:12px;font-weight:700;background:linear-gradient(135deg,var(--ac),var(--ac2));color:#10224a;animation:pop .35s both}
.chip.x{background:var(--bad);color:#4a1022}
.arr{color:var(--mu)}
@keyframes pop{from{transform:scale(.6);opacity:0}to{transform:none;opacity:1}}
.step{border:1px solid var(--bd);border-left:4px solid var(--ok);border-radius:10px;padding:8px 12px;margin:8px 0;font-size:13.5px;animation:pop .35s both}
.step.f{border-left-color:var(--bad)}
.step code{font-family:ui-monospace,Menlo,Consolas,monospace;color:color-mix(in srgb,var(--ac) 65%,var(--tx))}
.msg{border-radius:12px;padding:12px 14px;margin-top:12px;border:1px solid var(--bd)}
.msg.ok{border-color:var(--ok);background:color-mix(in srgb,var(--ok) 10%,transparent)}
.msg.bad{border-color:var(--bad);background:color-mix(in srgb,var(--bad) 10%,transparent)}
.msg.w{border-color:var(--warn);background:color-mix(in srgb,var(--warn) 10%,transparent)}
.leg{display:flex;flex-wrap:wrap;gap:14px;font-size:12.5px;color:var(--mu);margin-top:8px}
.leg i{display:inline-block;width:22px;height:0;border-top:3px solid;vertical-align:middle;margin-right:5px}
svg text{fill:var(--tx);font-family:system-ui,sans-serif}
.pn-c{fill:color-mix(in srgb,var(--lav) 40%,var(--bg2));stroke:var(--lav);stroke-width:2.5}
.pn-c.d{stroke:var(--bad)!important;fill:color-mix(in srgb,var(--bad) 45%,var(--bg2))!important;filter:drop-shadow(0 0 8px var(--bad))}
.rn{fill:color-mix(in srgb,var(--ac2) 28%,var(--bg2));stroke:var(--ac2);stroke-width:2.5}
.rn.d{stroke:var(--bad)!important;filter:drop-shadow(0 0 8px var(--bad))}
.dot{stroke:var(--rc);stroke-width:2}.dot.u{fill:var(--rc)}.dot.f{fill:none}
label.ck{font-size:13px;color:var(--mu);display:flex;gap:6px;align-items:center}
.ex{margin-top:16px;font-size:12.5px;color:var(--mu)}
</style>
</head>
<body>
<div class="wrap">
<header>
 <div><h1>DeadlockLab</h1><div class="sub">Banker’s algorithm · safe-sequence finder · resource-allocation graph · deadlock detection</div></div>
 <div class="row">
  <span id="s1" class="pill"></span><span id="s2" class="pill"></span>
  <select id="pre"><option value="0">Preset: Safe state (textbook)</option><option value="1">Preset: Unsafe state</option><option value="2">Preset: Circular deadlock</option></select>
  <button id="th">◐ Theme</button>
 </div>
</header>
<div class="grid">
 <section class="card">
  <h2>System state</h2>
  <div class="row" style="margin-bottom:10px">
   <button id="aP">+ Process</button><button id="rP">− Process</button><button id="aR">+ Resource</button><button id="rR">− Resource</button><button id="clr">Clear</button>
  </div>
  <div class="tw"><table id="tb"></table></div>
  <div class="ex">Need = Max − Allocation. <b>Request</b> holds each process’s <i>currently blocked</i> request, used for deadlock detection and the graph.</div>
 </section>
 <section class="card">
  <div class="tabs"><button data-t="0" class="on">Safe sequence</button><button data-t="1">Request simulator</button><button data-t="2">Allocation graph</button><button data-t="3">Detection</button></div>
  <div class="panel on" id="p0"></div>
  <div class="panel" id="p1">
   <h2>Pretend a process asks for resources</h2>
   <div class="row"><span>Process</span><select id="rp"></select><span id="rq"></span></div>
   <div class="row" style="margin-top:12px"><button class="pri" id="chk">Run Banker’s check</button><button id="gr" disabled>Grant request</button></div>
   <div id="rr"></div>
  </div>
  <div class="panel" id="p2">
   <div class="row" style="justify-content:space-between"><h2 style="margin:0">Resource-allocation graph</h2><label class="ck"><input type="checkbox" id="cl">show max-claim edges</label></div>
   <div class="tw"><div id="rag" style="min-width:620px"></div></div>
   <div class="leg"><span><i style="border-color:var(--ac)"></i>assignment R→P</span><span><i style="border-color:var(--peach);border-top-style:dashed"></i>request P→R</span><span><i style="border-color:var(--mu);border-top-style:dotted"></i>claim</span><span><i style="border-color:var(--bad)"></i>cycle</span></div>
   <div id="cyc"></div>
  </div>
  <div class="panel" id="p3"></div>
 </section>
</div>
</div>
<script>
function api(p,b){try{const x=new XMLHttpRequest();x.open("POST",p,false);x.setRequestHeader("Content-Type","application/json");x.send(JSON.stringify(b));if(x.status==200)return JSON.parse(x.responseText)}catch(e){}return null}
function safety(alloc,nd,av){return api("/api/safety",{alloc,need:nd,avail:av})||safetyJS(alloc,nd,av)}
function detect(){return api("/api/detect",{alloc:S.alloc,req:S.req,avail:S.avail})||detectJS()}
const $=s=>document.querySelector(s),N=i=>String.fromCharCode(65+i),C=["ac","lav","pink","mint","peach","ac2","sun"];
const Z=(n,m)=>Array.from({length:n},()=>Array(m).fill(0));
const PRE=[
{alloc:[[0,1,0],[2,0,0],[3,0,2],[2,1,1],[0,0,2]],max:[[7,5,3],[3,2,2],[9,0,2],[2,2,2],[4,3,3]],avail:[3,3,2]},
{alloc:[[0,1,0],[2,0,0],[3,0,2],[2,1,1],[0,0,2]],max:[[7,5,3],[3,2,2],[9,0,2],[2,2,2],[4,3,3]],avail:[0,1,0]},
{alloc:[[1,0,0],[0,1,0],[0,0,1]],max:[[1,1,0],[0,1,1],[1,0,1]],req:[[0,1,0],[0,0,1],[1,0,0]],avail:[0,0,0]}];
let S,pend=null;
const need=()=>S.alloc.map((r,i)=>r.map((v,j)=>Math.max(0,S.max[i][j]-v)));
const f=a=>"("+a.join(", ")+")";
const le=(a,b)=>a.every((v,j)=>v<=b[j]);
function load(k){S=JSON.parse(JSON.stringify(PRE[k]));S.req=S.req||Z(S.alloc.length,S.avail.length);build()}
function build(){
 const n=S.alloc.length,m=S.avail.length,h=(c,cl)=>`<th class="g ${cl}" colspan="${m}">${c}</th>`;
 const sub=()=>[...Array(m)].map((_,j)=>`<th>${N(j)}</th>`).join("");
 const inp=(k,i)=>[...Array(m)].map((_,j)=>`<td><input type="number" min="0" data-k="${k}" data-i="${i}" data-j="${j}" value="${S[k][i][j]}"></td>`).join("");
 let t=`<tr><th></th>${h("Allocation","")}${h("Max","b")}${h("Request","c")}${h("Need","d")}</tr><tr><th></th>${sub()+sub()+sub()+sub()}</tr>`;
 for(let i=0;i<n;i++)t+=`<tr id="r${i}"><td class="pn"><span class="pp" style="background:var(--${C[i%7]})">P${i}</span></td>${inp("alloc",i)+inp("max",i)+inp("req",i)}${[...Array(m)].map((_,j)=>`<td class="need" id="n${i}_${j}"></td>`).join("")}</tr>`;
 t+=`<tr><td class="pn" style="color:color-mix(in srgb,var(--ac2) 60%,var(--tx))">Available</td>${[...Array(m)].map((_,j)=>`<td><input type="number" min="0" data-k="avail" data-j="${j}" value="${S.avail[j]}"></td>`).join("")}</tr>`;
 $("#tb").innerHTML=t;
 $("#rp").innerHTML=[...Array(n)].map((_,i)=>`<option value="${i}">P${i}</option>`).join("");
 $("#rq").innerHTML=[...Array(m)].map((_,j)=>`${N(j)} <input type="number" min="0" value="0" class="rqi">`).join(" ");
 pend=null;$("#rr").innerHTML="";$("#gr").disabled=true;update();
}
function safetyJS(alloc,nd,av){
 const n=alloc.length;let w=[...av],fin=Array(n).fill(false),seq=[],steps=[],go=true;
 while(go){go=false;for(let i=0;i<n;i++)if(!fin[i]&&le(nd[i],w)){const a=w.map((x,j)=>x+alloc[i][j]);steps.push({i,w:[...w],n:nd[i],a});w=a;fin[i]=true;seq.push(i);go=true}}
 return{safe:seq.length==n,seq,steps,w,stuck:fin.map((x,i)=>x?-1:i).filter(i=>i>=0)};
}
function detectJS(){
 const n=S.alloc.length;let w=[...S.avail],fin=S.alloc.map(r=>r.every(v=>!v)),go=true,ord=[];
 while(go){go=false;for(let i=0;i<n;i++)if(!fin[i]&&le(S.req[i],w)){w=w.map((x,j)=>x+S.alloc[i][j]);fin[i]=true;ord.push(i);go=true}}
 return{dead:fin.map((x,i)=>x?-1:i).filter(i=>i>=0),ord,w};
}
function update(){
 const nd=need(),n=S.alloc.length,m=S.avail.length;
 for(let i=0;i<n;i++){const bad=S.alloc[i].some((v,j)=>v>S.max[i][j]);$("#r"+i).classList.toggle("bad",bad);for(let j=0;j<m;j++)$(`#n${i}_${j}`).textContent=nd[i][j]}
 const sf=safety(S.alloc,nd,S.avail),dt=detect();
 $("#s1").className="pill "+(sf.safe?"ok":"bad");$("#s1").textContent=(sf.safe?"✔ Safe state":"✖ Unsafe state");
 $("#s2").className="pill "+(dt.dead.length?"bad":"ok");$("#s2").textContent=dt.dead.length?"☠ Deadlock detected":"✔ No deadlock";
 for(let i=0;i<n;i++)$("#r"+i).classList.toggle("dl",dt.dead.includes(i));
 showSafe(sf);showDet(dt);rag();
}
function showSafe(sf,play){
 const nd=need();let h=`<h2>Safety algorithm</h2><div class="row"><button class="pri" id="pl">▶ Replay animation</button><span style="color:var(--mu);font-size:13px">Work starts as Available = ${f(S.avail)}</span></div>`;
 h+=`<div class="seq">`+(sf.safe?sf.seq.map((i,k)=>`${k?'<span class="arr">→</span>':''}<span class="chip" style="animation-delay:${k*.12}s;background:var(--${C[i%7]});color:#2b2d57">P${i}</span>`).join(""):`<span class="chip x">No safe sequence</span>`)+`</div>`;
 sf.steps.forEach((s,k)=>h+=`<div class="step" style="animation-delay:${k*.15}s;border-left-color:var(--${C[s.i%7]})"><b>Step ${k+1} · P${s.i}</b> can finish: Need <code>${f(s.n)}</code> ≤ Work <code>${f(s.w)}</code><br>Releases its allocation → Work = <code>${f(s.a)}</code></div>`);
 if(!sf.safe)h+=`<div class="msg bad"><b>Unsafe.</b> With Work = <code>${f(sf.w)}</code> none of ${sf.stuck.map(i=>"P"+i).join(", ")} can be satisfied (e.g. P${sf.stuck[0]} needs <code>${f(nd[sf.stuck[0]])}</code>). The system may deadlock if these processes request their maximum.</div>`;
 else h+=`<div class="msg ok"><b>Safe.</b> Every process can run to completion in the order above, so the system can avoid deadlock.</div>`;
 $("#p0").innerHTML=h;$("#pl").onclick=()=>showSafe(sf);
}
function showDet(d){
 let h=`<h2>Deadlock detection (using Request matrix)</h2>`;
 h+=d.dead.length?`<div class="msg bad"><b>Deadlocked processes:</b> ${d.dead.map(i=>`<span class="chip x">P${i}</span>`).join(" ")}<br>They hold resources and wait on requests that can never be met, even after all other processes finish (final Work = <code>${f(d.w)}</code>).</div>`:`<div class="msg ok"><b>No deadlock.</b> Processes can all finish; the order the detector found: ${d.ord.length?d.ord.map(i=>"P"+i).join(" → "):"all idle"}.</div>`;
 h+=`<p class="ex">Method: Work = Available; a process whose allocation is zero is marked finished; repeat – find an unfinished Pi with Request ≤ Work, add its allocation to Work, mark it finished. Any process left unfinished is deadlocked. Fix suggestion: ${d.dead.length?"abort a deadlocked process or preempt a resource it holds.":"none needed."}</p>`;
 $("#p3").innerHTML=h;
}
function rag(){
 const n=S.alloc.length,m=S.avail.length,W=Math.max(700,Math.max(n,m)*130+60),H=380,sh=$("#cl").checked,nd=need();
 const tot=j=>S.avail[j]+S.alloc.reduce((a,r)=>a+r[j],0),rw=j=>Math.max(70,20+Math.min(tot(j),14)*16);
 const P=i=>({x:W/(n+1)*(i+1),y:80,hw:26,hh:26,id:i}),R=j=>({x:W/(m+1)*(j+1),y:300,hw:rw(j)/2,hh:26,id:n+j});
 const E=[];
 for(let i=0;i<n;i++)for(let j=0;j<m;j++){
  if(S.alloc[i][j])E.push({a:R(j),b:P(i),t:"a",c:S.alloc[i][j]});
  if(S.req[i][j])E.push({a:P(i),b:R(j),t:"r",c:S.req[i][j]});
  if(sh&&nd[i][j])E.push({a:P(i),b:R(j),t:"c",c:nd[i][j]});
 }
 const V=n+m,re=Array.from({length:V},()=>Array(V).fill(false));
 E.filter(e=>e.t!="c").forEach(e=>re[e.a.id][e.b.id]=true);
 for(let k=0;k<V;k++)for(let i=0;i<V;i++)for(let j=0;j<V;j++)if(re[i][k]&&re[k][j])re[i][j]=true;
 const cy=v=>re[v][v];
 const clip=(o,dx,dy)=>{const t=Math.min(o.hw/Math.abs(dx||1e-9),o.hh/Math.abs(dy||1e-9));return t};
 const col={a:"var(--ac)",r:"var(--peach)",c:"var(--mu)"};
 let s=`<svg viewBox="0 0 ${W} ${H}" width="100%"><defs>`+["a","r","c","x"].map(k=>`<marker id="m${k}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="8" markerHeight="8" orient="auto-start-reverse"><path d="M0 0L10 5L0 10z" fill="${k=="x"?"var(--bad)":col[k]}"/></marker>`).join("")+`</defs>`;
 let cycEdges=0;
 E.forEach(e=>{
  const pr=e.a.id<n?e.a:e.b,rs=e.a.id<n?e.b:e.a,dx=rs.x-pr.x,dy=rs.y-pr.y,L=Math.hypot(dx,dy),ux=dx/L,uy=dy/L;
  const tp=clip(pr,dx,dy),tr=clip(rs,dx,dy),ta=Math.min(tp,L*.4),tb=Math.min(tr,L*.4);
  const sg=e.a==pr?1:-1;let ax=pr.x+ux*ta,ay=pr.y+uy*ta,bx=rs.x-ux*(tb+4),by=rs.y-uy*(tb+4);
  if(sg<0){[ax,ay,bx,by]=[bx+ux*4,by+uy*4,ax-ux*4,ay-uy*4]}
  const off=e.t=="a"?30:e.t=="r"?-30:0,cx=(pr.x+rs.x)/2-uy*off,cyy=(pr.y+rs.y)/2+ux*off;
  const hot=e.t!="c"&&re[e.b.id][e.a.id];if(hot)cycEdges++;
  const k=hot?"x":e.t;
  s+=`<path d="M${ax} ${ay}Q${cx} ${cyy} ${bx} ${by}" fill="none" stroke="${hot?"var(--bad)":col[e.t]}" stroke-width="${hot?3.2:2.2}" ${e.t=="r"?'stroke-dasharray="7 5"':e.t=="c"?'stroke-dasharray="2 5"':""} marker-end="url(#m${k})" opacity="${e.t=="c"?.55:1}"/>`;
  if(e.c>1)s+=`<text x="${(ax+bx)/2+(cx-(ax+bx)/2)/2}" y="${(ay+by)/2+(cyy-(ay+by)/2)/2-4}" font-size="12" text-anchor="middle" font-weight="700">×${e.c}</text>`;
 });
 const dd=detect().dead;
 for(let i=0;i<n;i++){const p=P(i);s+=`<circle class="pn-c ${dd.includes(i)?"d":""}" style="stroke:var(--${C[i%7]});fill:color-mix(in srgb,var(--${C[i%7]}) 50%,var(--bg2))" cx="${p.x}" cy="${p.y}" r="26"/><text x="${p.x}" y="${p.y+5}" text-anchor="middle" font-weight="700" font-size="15">P${i}</text>`}
 for(let j=0;j<m;j++){const r=R(j),T=Math.min(tot(j),14),used=S.alloc.reduce((a,x)=>a+x[j],0);
  s+=`<rect class="rn ${cy(r.id)&&dd.length?"d":""}" style="stroke:var(--${C[(j+3)%7]});fill:color-mix(in srgb,var(--${C[(j+3)%7]}) 30%,var(--bg2))" x="${r.x-r.hw}" y="${r.y-26}" width="${r.hw*2}" height="52" rx="10"/><text x="${r.x}" y="${r.y+46}" text-anchor="middle" font-size="13" font-weight="700">R${N(j)} (${tot(j)})</text>`;
  for(let k=0;k<T;k++)s+=`<circle class="dot ${k<used?"u":"f"}" style="--rc:var(--${C[(j+3)%7]})" cx="${r.x-(T-1)*8+k*16}" cy="${r.y}" r="5.5"/>`;
 }
 $("#rag").innerHTML=s+"</svg>";
 const any=[...Array(V)].some(cy);
 $("#cyc").innerHTML=any?`<div class="msg ${dd.length?"bad":"w"}"><b>Cycle found</b> in the graph. ${dd.length?"Since the cycle also leaves processes unable to proceed, this is a <b>deadlock</b>.":"With multiple instances a cycle is necessary but not sufficient for deadlock – here some process can still finish and break it."}</div>`:`<div class="msg ok"><b>No cycle.</b> The graph is acyclic, so no deadlock is possible in this state.</div>`;
}
document.addEventListener("input",e=>{
 const d=e.target.dataset;if(!d||!d.k)return;const v=Math.max(0,parseInt(e.target.value)||0);
 d.k=="avail"?S.avail[+d.j]=v:S[d.k][+d.i][+d.j]=v;update();
});
$("#chk").onclick=()=>{
 const i=+$("#rp").value,r=[...document.querySelectorAll(".rqi")].map(x=>Math.max(0,parseInt(x.value)||0)),nd=need();pend=null;$("#gr").disabled=true;let c,h;
 if(r.every(v=>!v)){c="w";h="Enter a non-zero request."}
 else if(!le(r,nd[i])){c="bad";h=`<b>Rejected – error.</b> P${i} asked for <code>${f(r)}</code> which exceeds its remaining need <code>${f(nd[i])}</code>.`}
 else if(!le(r,S.avail)){c="w";h=`<b>P${i} must wait.</b> Request <code>${f(r)}</code> exceeds Available <code>${f(S.avail)}</code>.`}
 else{
  const a=S.alloc.map(x=>[...x]),nn=nd.map(x=>[...x]),av=S.avail.map((v,j)=>v-r[j]);a[i]=a[i].map((v,j)=>v+r[j]);nn[i]=nn[i].map((v,j)=>v-r[j]);
  const t=safety(a,nn,av);
  if(t.safe){c="ok";h=`<b>Request can be granted safely.</b> Pretend-allocation leaves Available = <code>${f(av)}</code> and a safe sequence exists:<div class="seq">${t.seq.map((x,k)=>`${k?'<span class="arr">→</span>':""}<span class="chip" style="background:var(--${C[x%7]});color:#2b2d57">P${x}</span>`).join("")}</div>`;pend=r;$("#gr").disabled=false}
  else{c="bad";h=`<b>Denied – unsafe.</b> Granting <code>${f(r)}</code> to P${i} would leave the system in an unsafe state (no process in ${t.stuck.map(x=>"P"+x).join(", ")} could finish). P${i} must wait.`}
 }
 $("#rr").innerHTML=`<div class="msg ${c}">${h}</div>`;
};
$("#gr").onclick=()=>{if(!pend)return;const i=+$("#rp").value;pend.forEach((v,j)=>{S.alloc[i][j]+=v;S.avail[j]-=v});const k=i;build();$("#rp").value=k;$("#rr").innerHTML=`<div class="msg ok">Request granted – state updated.</div>`;};
document.querySelectorAll(".tabs button").forEach(b=>b.onclick=()=>{document.querySelectorAll(".tabs button").forEach(x=>x.classList.toggle("on",x==b));document.querySelectorAll(".panel").forEach((p,i)=>p.classList.toggle("on",i==+b.dataset.t))});
$("#pre").onchange=e=>load(+e.target.value);
$("#cl").onchange=rag;
$("#aP").onclick=()=>{if(S.alloc.length<8){const m=S.avail.length;["alloc","max","req"].forEach(k=>S[k].push(Array(m).fill(0)));build()}};
$("#rP").onclick=()=>{if(S.alloc.length>1){["alloc","max","req"].forEach(k=>S[k].pop());build()}};
$("#aR").onclick=()=>{if(S.avail.length<6){["alloc","max","req"].forEach(k=>S[k].forEach(r=>r.push(0)));S.avail.push(0);build()}};
$("#rR").onclick=()=>{if(S.avail.length>1){["alloc","max","req"].forEach(k=>S[k].forEach(r=>r.pop()));S.avail.pop();build()}};
$("#clr").onclick=()=>{const n=S.alloc.length,m=S.avail.length;S={alloc:Z(n,m),max:Z(n,m),req:Z(n,m),avail:Array(m).fill(0)};build()};
$("#th").onclick=()=>{const r=document.documentElement,d=getComputedStyle(r).colorScheme.startsWith("dark");r.dataset.theme=d?"light":"dark"};
load(0);
</script>
</body>
</html>
'''


class _Handler(http.server.BaseHTTPRequestHandler):
    def log_message(self, *args):          # keep the terminal quiet
        pass

    def _send(self, code, body, ctype="application/json"):
        data = body if isinstance(body, bytes) else body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype + "; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self):
        if self.path.split("?")[0] in ("/", "/index.html"):
            self._send(200, WEB_HTML, "text/html")
        else:
            self._send(404, "{}")

    def do_POST(self):
        try:
            body = json.loads(self.rfile.read(int(self.headers.get("Content-Length", 0))) or b"{}")
            if self.path == "/api/safety":
                self._send(200, json.dumps(api_safety(body)))
            elif self.path == "/api/detect":
                self._send(200, json.dumps(api_detect(body)))
            else:
                self._send(404, "{}")
        except Exception as exc:           # malformed input -> the page falls back to its own copy
            self._send(400, json.dumps({"error": str(exc)}))


def _state_from(alloc, mx, avail, req=None):
    n, m = len(alloc), len(avail)
    return SystemState([f"P{i}" for i in range(n)], [chr(65 + j) for j in range(m)],
                       alloc, mx, avail, req or [[0] * m for _ in range(n)])


def api_safety(d):
    """Banker's safety algorithm executed in Python for the web page."""
    mx = [[a + n for a, n in zip(ra, rn)] for ra, rn in zip(d["alloc"], d["need"])]
    r = safety_algorithm(_state_from(d["alloc"], mx, d["avail"]))
    return {"safe": r.safe, "seq": r.sequence, "w": r.final_work, "stuck": r.stuck,
            "steps": [{"i": s.process, "w": s.work_before, "n": s.need, "a": s.work_after} for s in r.steps]}


def api_detect(d):
    """Deadlock detection executed in Python for the web page."""
    n, m = len(d["alloc"]), len(d["avail"])
    r = detect_deadlock(_state_from(d["alloc"], [[0] * m for _ in range(n)], d["avail"], d["req"]))
    return {"dead": r.deadlocked, "ord": r.order, "w": r.final_work}


def launch_web() -> int:
    server = http.server.HTTPServer(("127.0.0.1", 0), _Handler)
    url = f"http://127.0.0.1:{server.server_address[1]}/"
    print("DeadlockLab web interface running at", url)
    print("(Banker's and detection algorithms are executed by Python. Press Ctrl+C here to stop.)")
    threading.Timer(0.6, lambda: webbrowser.open(url)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nstopped")
    return 0


if __name__ == "__main__":
    sys.exit(main())