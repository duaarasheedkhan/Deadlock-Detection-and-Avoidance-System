# DeadlockLab - Deadlock Detection and Avoidance Tool

**Course:** Operating Systems (5th semester) &nbsp;|&nbsp; **Project area:** Deadlock detection and avoidance
(Banker's algorithm, safe-sequence finder, resource-allocation graph)

| Member | Roll number |
|---|---|
| Duaa Rasheed | 01-134242-040 |
| Maarij Niazi | 01-134242-059 |

DeadlockLab is a simulator written in **Python 3** (standard library only for the tool itself) that lets you
build a system of processes and resources and then:

* check whether the state is **safe** and print the **safe sequence** step by step (Banker's safety algorithm)
* **count and list every safe sequence** (bitmask dynamic programming, cross-checked by brute force in the tests)
* simulate a **resource request** and decide *grant / must wait / deny (unsafe) / invalid* (resource-request algorithm)
* draw the **resource-allocation graph**, highlight cycles and build the **wait-for graph**
* **detect deadlock** with multiple resource instances and rank **recovery victims**
* use it from a **command line** or a colourful **Tkinter GUI**

## Requirements

* Python 3.9 or newer (developed and tested on Python 3.12)
* Tkinter (bundled with the Windows/macOS installers; on Ubuntu: `sudo apt install python3-tk`)
* Optional, only for the report-figure helper scripts: `pip install -r requirements.txt` (matplotlib, Pillow)

## Build / run (VS Code)

1. `File > Open Folder...` and choose this folder; select a Python 3.9+ interpreter (`Ctrl+Shift+P > Python: Select Interpreter`).
2. Press **F5** and pick **DeadlockLab: GUI** (or any other entry in the *Run and Debug* list).
3. Run the tests: `Terminal > Run Task... > Run unit tests`.
4. "Build" = `Terminal > Run Build Task` (byte-compiles every module; Python has no link step).

Linux / WSL / macOS users can use `make` instead:

| Command | What it does |
|---|---|
| `make build` | byte-compile all modules (syntax check) |
| `make test` | run the 33 unit tests |
| `make demo` | run every sample system through the CLI |
| `make run` | sample session: safety, request and detection |
| `make gui` | open the graphical interface |
| `make bench` / `make figures` | performance benchmark / regenerate report figures |

On plain Windows use `python` instead of `python3`, e.g. `python src/main.py demo`.

## Usage examples

```text
python src/main.py                                   # no arguments = GUI
python src/main.py safety  samples/textbook_safe.json --all
python src/main.py request samples/textbook_safe.json --process P1 --vector 1 0 2
python src/main.py request samples/textbook_safe.json --process P1 --vector 1 0 2 --apply new_state.json
python src/main.py detect  samples/deadlock_cycle.json
python src/main.py graph   samples/deadlock_cycle.json --dot rag.dot   # dot -Tpng rag.dot -o rag.png
python src/main.py demo
```

Exit codes: `0` safe / granted / no deadlock, `1` unsafe / denied / deadlock, `2` input error.
Real output for every command is stored in `tests/expected/` and in the report.

### Input file format (JSON)

```json
{
  "name": "My system",
  "processes": ["P0", "P1"],
  "resources": ["A", "B"],
  "available": [1, 0],
  "allocation": [[0, 1], [1, 0]],
  "max":        [[1, 1], [1, 1]],
  "request":    [[0, 0], [0, 1]]
}
```
`request` (what each process is *currently blocked on*) is optional and used for detection and the graph.
If `max` is omitted it defaults to `allocation + request`.

## Repository structure

```
OS_Project_GroupXX_DeadlockLab/
├── README.md
├── Makefile
├── requirements.txt
├── .vscode/          # launch.json, tasks.json, settings.json for VS Code
├── src/
│   ├── main.py       # entry point (GUI or CLI)
│   └── deadlock/     # models.py  banker.py  detection.py  rag.py  cli.py  gui.py
├── tests/            # unittest suite (33 tests) + expected/ golden outputs
├── samples/          # 5 sample systems (safe, unsafe, deadlock, cycle-without-deadlock, philosophers)
├── tools/            # benchmark.py, make_figures.py, screenshots.py (helper scripts)
└── docs/             # report, proposal, slides, contribution form, demo script, diagrams/
```
The `include/` folder of the C/C++ template is not needed because Python has no header files.

## Algorithms in one paragraph

*Safety:* Work = Available; repeatedly let any process with Need <= Work finish and release its allocation.
All finish => safe. O(m n^2). *Request:* check Request <= Need, then <= Available, pretend-allocate and keep the
allocation only if the new state is safe. *Detection:* same idea using the Request matrix instead of Need; unfinished
processes are deadlocked. *Graph:* assignment edges R->P, request edges P->R; elementary cycles are found by DFS.
With single-instance resources a cycle means deadlock; with multiple instances it is only necessary, so the matrix
algorithm decides.

## Team workflow

Each member commits their own modules regularly (see `docs/OS_Project_GroupXX_Contribution_Form.docx`).
