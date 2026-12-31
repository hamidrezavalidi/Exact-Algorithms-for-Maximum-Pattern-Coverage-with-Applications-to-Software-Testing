"""Reproduces the experiments: python3 run.py COMMAND [--threads N] [--limit SECONDS]

General solver on prime arrays
  bounds              bounds at the root                                   Table 1
  solvers             comparison with Gurobi, CP-SAT, and toulbar2         Table 2
  components          contribution of the bounds                           Table 3
  blocks              effect of the block bound on 5 by 5 instances        Section 6.4
  arrays              proof and enumeration, arrays up to 5 by 5           Table 4
  array-4x6           proof and enumeration, about 2 processor hours       Table 4
  cube                proof for the cube, about 190 processor hours        Table 4

Column solver on software models (run get_models.py first)
  testing             column solver on eight instances                     Table 5
  testing-solvers     Gurobi, CP-SAT, and toulbar2 on these instances      Table 5
  testing-components  contribution of the bounds                           Table 6
  values              certified values of the column solver                Figure 1
  values-extended     14 values that need the additional bounds            Figure 1
  values-cpsat        values proved by CP-SAT                              Figure 1

  tables              all commands for Tables 1 to 6 except array-4x6 and cube
  tests               random tests against brute force
  figure              draws docs/coverage.svg from results/values.csv

Results are printed and appended to out/COMMAND.txt. Runs of the other solvers that are already in this file are skipped,
so an interrupted command can be repeated. Failed runs are only printed.
"""
import argparse
import csv
import os
import re
import statistics
import subprocess
import sys
import threading
import time

from instances import prime_array, software

ROOT = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(ROOT, "out")
SHAPES = {name: tuple(map(int, name.split("x"))) for name in "2x3 3x3 2x4 3x4 4x4 2x5 3x5 4x5 5x5 2x6 3x6 4x6 3x3x3".split()}
OPTIMUM = dict(zip(SHAPES, (18, 30, 25, 43, 63, 34, 58, 86, 116, 42, 73, 110, 82)))
LOOKAHEAD = {"2x3": 3, "3x3": 4, "2x4": 4, "3x4": 6, "2x5": 5, "3x5": 7, "4x4": 8, "2x6": 6}
SPLITTING = "-F 0 -A 8 -An 10 -Ai 50 -R 4 -G 4"  # look-ahead with short sampling and adaptive splitting
TESTING = [("SystemMgmt", 5), ("Healthcare2", 4), ("Healthcare2", 7), ("Banking2", 4)]
TESTING += [("ProcessorComm1", 5), ("spins", 4), ("spins", 7), ("bugzilla", 3)]
LOCK = threading.Lock()


def log(command, text):
    with LOCK:
        print(text, flush=True)
        with open(os.path.join(OUT, command + ".txt"), "a") as f:
            f.write(text + "\n")


def run(arguments, limit=None):
    """Runs a program in out/. Returns its output, wall-clock seconds, and processor seconds."""
    import resource

    before, start = resource.getrusage(resource.RUSAGE_CHILDREN), time.time()
    try:
        result = subprocess.run(arguments, cwd=OUT, capture_output=True, text=True, timeout=limit)
        output = result.stdout + (result.stderr if result.returncode else "")
    except subprocess.TimeoutExpired:
        output = "TIME LIMIT"
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    return output, time.time() - start, after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime


# ---------------------------------------------------------------------------------------------- general solver


def prime(name):
    if not os.path.exists(os.path.join(OUT, name + ".ord")):
        prime_array.write(SHAPES[name], os.path.join(OUT, name))
    return name


def general(name, threshold, options, order=None):
    """Calls the general solver. Returns best value (-1 if the threshold is not reached), nodes, solutions, times."""
    with open(os.path.join(OUT, name + ".ord")) as f:
        order = order or f.read().strip()
    solver = os.path.join(ROOT, "src", "general")
    command = [solver, name + ".txt", "-t", str(threshold), "-o", order, "-s", name + ".sym", *options.split()]
    output, wall, cpu = run(command)
    done = re.search(r"^COMPLETE best (-?\d+) threshold \d+ nodes (\d+)", output, re.M)
    best, nodes = map(int, done.groups()) if done else (None, None)
    solutions = len({line for line in output.splitlines() if line.startswith("H ")})
    return dict(best=best, nodes=nodes, solutions=solutions, wall=wall, cpu=cpu, output=output)


def bounds(a):
    for name, shape in SHAPES.items():
        order = ",".join(map(str, prime_array.center_first(shape)))
        output = general(prime(name), 10**6, "-F 0 -A 0 -blocks 0", order)["output"]
        size = re.search(r"cells (\d+) groups (\d+) witnesses (\d+)", output)
        root = re.search(r"root ([\d.]+) priced ([\d.]+)", output)
        text = "cells {} patterns {} distinct witnesses {}".format(*size.groups())
        log("bounds", f"{name} {text} prefix-tree bound {root[1]} prepaid bound {root[2]}")
    baselines("bounds", [("general", name, "gurobi-lp", s) for name in SHAPES for s in ("", "--strong")], a.limit or 1800)


def solvers(a):
    names = ("2x3", "3x3", "2x4", "3x4", "4x4")
    for name in names:
        runs = [general(prime(name), 1, f"-F 0 -A {LOOKAHEAD[name]} -j 1") for _ in range(3)]
        log("solvers", f"{name} general solver: best {runs[0]['best']} seconds {statistics.median(r['wall'] for r in runs):.2f}")
    others = [("gurobi", ""), ("gurobi", "--strong"), ("cpsat", ""), ("cpsat", "--strong"), ("toulbar2", "")]
    baselines("solvers", [("general", name, *solver) for name in names for solver in others], a.limit or 540)


def components(a):
    tables = "-blocks 0 -p 1500 -F 0 -A"
    versions = {
        "A0 prefix-tree bound": ("-blocks 0 -p 0", "-blocks 0 -p 0"),
        "A1 root prepayment": ("-blocks 0 -p 1500", "-blocks 0 -p 1500"),
        "A2 repricing of shallow nodes": ("-blocks 0 -p 1500 -d 6 -i 12", "-blocks 0 -p 1500 -d 8 -i 6"),
        "A3 tables": (f"{tables} 0 -pair 0", f"{tables} 0 -pair 0"),
        "A4 look-ahead pricing": (f"{tables} 6 -pair 0", f"{tables} 8 -pair 0"),
        "A5 conflict bound": (f"{tables} 6", f"{tables} 8"),
    }

    def measure(name, label, options, repeat):
        runs = [general(prime(name), OPTIMUM[name] + 1, options + " -j 1") for _ in range(repeat)]
        assert runs[0]["best"] == -1, (name, label)
        seconds = statistics.median(r["wall"] for r in runs)
        log("components", f"{name} {label}: nodes {runs[0]['nodes']} seconds {seconds:.2f}")

    slow = []
    for label, (small, large) in versions.items():
        measure("3x4", label, small, 3)
        if label[:2] in ("A4", "A5"):
            measure("4x4", label, large, 3)
        else:
            slow.append((label, large))
    # The four weaker versions need up to five hours each on the 4 by 4 array and run at the same time.
    lanes = [threading.Thread(target=measure, args=("4x4", *version, 1)) for version in slow]
    for lane in lanes:
        lane.start()
    for lane in lanes:
        lane.join()


def blocks(a):
    shape = SHAPES["5x5"]
    prime_array.write(shape, os.path.join(OUT, "5x5-base5"), base=5, seed=5)
    prime_array.write(shape, os.path.join(OUT, "5x5-base6"), base=6)
    for name, threshold, length in ((prime("5x5"), 117, 4), ("5x5-base5", 141, 3), ("5x5-base6", 90, 3)):
        for label, option in (("with blocks", ""), ("without blocks", "-blocks 0")):
            r = general(name, threshold, f"{SPLITTING} -c {length} -j {a.threads} {option}")
            log("blocks", f"{name} threshold {threshold} {label}: best {r['best']} nodes {r['nodes']} processor seconds {r['cpu']:.1f}")


def prove_and_list(command, name, options):
    optimum = OPTIMUM[name]
    repeat = 3 if options.endswith("-j 1") else 1
    proof = [general(prime(name), optimum + 1, options) for _ in range(repeat)]
    listing = [general(name, optimum, options + " -H") for _ in range(repeat)]
    assert proof[0]["best"] == -1 and listing[0]["best"] == optimum, name
    seconds = [statistics.median(r["cpu"] for r in runs) for runs in (proof, listing)]
    text = f"{name} optimum {optimum} solutions {listing[0]['solutions']} nodes {proof[0]['nodes']}"
    log(command, f"{text} processor seconds: proof {seconds[0]:.2f} enumeration {seconds[1]:.2f}")


def arrays(a):
    for name, depth in LOOKAHEAD.items():
        prove_and_list("arrays", name, f"-F 0 -A {depth} -j 1")
    for name, length in (("4x5", 3), ("3x6", 3), ("5x5", 4)):
        prove_and_list("arrays", name, f"{SPLITTING} -c {length} -j {a.threads}")


def array_4x6(a):
    prove_and_list("array-4x6", "4x6", f"{SPLITTING} -c 4 -j {a.threads}")


def cube(a):
    r = general(prime("3x3x3"), 83, f"{SPLITTING} -c 4 -j {a.threads} -f 3x3x3.log")
    log("cube", f"3x3x3 threshold 83: best {r['best']} nodes {r['nodes']} processor hours {r['cpu'] / 3600:.1f}")


# ---------------------------------------------------------------------------------------------- software testing


def values_table():
    with open(os.path.join(ROOT, "results", "values.csv")) as f:
        return [(r["system"], int(r["tests"]), int(r["optimum"]), r["proof"]) for r in csv.DictReader(f)]


def column(system, tests, options="", solver="column", limit=None):
    """Calls a column solver. Returns the optimum (None after the time limit) and the wall-clock seconds."""
    command = [os.path.join(ROOT, "src", solver), os.path.join(ROOT, "models", system), str(tests), *options.split()]
    output, wall, _ = run(command, limit)
    answer = re.match(r"OPT (\d+)", output)
    assert answer or output == "TIME LIMIT", output
    return int(answer[1]) if answer else None, wall


def testing(a):
    expected = {(s, n): v for s, n, v, _ in values_table()}
    for system, tests in TESTING:
        runs = [column(system, tests) for _ in range(3)]
        assert runs[0][0] == expected[system, tests]
        log("testing", f"{system}-{tests} column solver: optimum {runs[0][0]} seconds {statistics.median(r[1] for r in runs):.3f}")


def testing_solvers(a):
    jobs = [("testing", f"{s}-{n}", solver, "") for s, n in TESTING for solver in ("gurobi", "cpsat", "toulbar2")]
    baselines("testing-solvers", jobs, a.limit or 540)


def testing_components(a):
    cases = [("spins", 7), ("spins", 8), ("Healthcare1", 8), ("Healthcare2", 8), ("Healthcare2", 9)]
    switches = {
        "all bounds": "",
        "without joint counts": "--no-split",
        "without repeated columns": "--no-repeat",
        "without agreement prices": "--no-prices",
    }
    for label, option in switches.items():
        text = []
        for system, tests in cases:
            runs = [column(system, tests, "--no-triples " + option, limit=120) for _ in range(1 if tests == 9 else 3)]
            seconds = statistics.median(r[1] for r in runs)
            text.append(f"{system}-{tests} " + (f"{seconds:.2f}" if runs[0][0] else ">120"))
        log("testing-components", f"{label}: " + ", ".join(text))


def values(a):
    limit, proved, open_ = a.limit or 60, 0, 0
    for system, tests, optimum, proof in values_table():
        if proof == "column solver":
            value, seconds = column(system, tests, limit=limit)
            assert value in (None, optimum), (system, tests, value)
            proved, open_ = proved + (value is not None), open_ + (value is None)
            log("values", f"{system}-{tests} {'time limit' if value is None else value} seconds {seconds:.2f}")
    log("values", f"{proved} values reproduced, {open_} not finished within {limit:g} seconds each")


def values_extended(a):
    for system, tests, optimum, proof in values_table():
        if proof == "extended column solver":
            value, seconds = column(system, tests, f"--jobs {a.threads}", "column_extended")
            assert value == optimum, (system, tests, value)
            log("values-extended", f"{system}-{tests} {value} seconds {seconds:.1f}")


def values_cpsat(a):
    jobs = [("testing", f"{s}-{n}", "cpsat", str(a.threads)) for s, n, _, proof in values_table() if proof == "CP-SAT"]
    baselines("values-cpsat", jobs, a.limit or 10800)


# ---------------------------------------------------------------------------------------------- other solvers


def baselines(command, jobs, limit):
    """Runs jobs (module, instance, solver, option). Gurobi runs inside this process, because an academic license counts
    every process as a session. The other solvers run at the same time in a second lane, one after the other."""
    path = os.path.join(OUT, command + ".txt")
    finished = open(path).read() if os.path.exists(path) else ""

    def execute(job):
        module, instance, solver, option = job
        key = " ".join(filter(None, (instance, solver, option))) + " |"
        if key in finished:
            return
        file = os.path.join(OUT, instance)
        system, _, tests = instance.partition("-")
        if module == "general":
            prime(instance)
        elif not os.path.exists(file + ".ord"):
            software.write(os.path.join(ROOT, "models", system), int(tests), file)
        if solver.startswith("gurobi"):
            from baselines import general as arrays_, testing as tests_
            from instances import mpc

            if module == "general":
                answer = arrays_.gurobi(*mpc.read(file + ".txt"), limit, option == "--strong", solver == "gurobi-lp")
            else:
                answer = tests_.gurobi(file, int(tests), limit)
        else:
            arguments = [file + ".txt"] if module == "general" else [file, tests]
            arguments = [sys.executable, "-m", "baselines." + module, *arguments, solver, str(limit), *option.split()]
            try:
                r = subprocess.run(arguments, cwd=ROOT, capture_output=True, text=True, timeout=limit + 900)
                if "status" not in r.stdout:
                    print(f"{key} failed: {r.stderr.strip()[-300:]}", flush=True)
                    return
                answer = r.stdout.strip().splitlines()[-1]
            except subprocess.TimeoutExpired:
                answer = "no result within the time limit"
        log(command, f"{key} {answer}")

    lane = threading.Thread(target=lambda: [execute(j) for j in jobs if not j[2].startswith("gurobi")])
    lane.start()
    for job in jobs:
        if job[2].startswith("gurobi"):
            try:
                execute(job)
            except Exception as error:  # not installed, no license, or out of memory
                print(f"{job[1]} {job[2]} {job[3]} failed: {error}", flush=True)
    lane.join()


# ---------------------------------------------------------------------------------------------- other commands


def tables(a):
    for command in (testing, testing_components, components, arrays, blocks, solvers, testing_solvers, bounds):
        command(a)


def tests(a):
    for module, *arguments in (["agreement_bound"], ["random_general", "1", "500"], ["random_column", "1", "300"]):
        r = subprocess.run([sys.executable, "-m", "tests." + module, *arguments], cwd=ROOT, capture_output=True, text=True)
        log("tests", (r.stdout + r.stderr).strip())
        assert r.returncode == 0, module


def figure(a):
    from docs import plot_coverage

    plot_coverage.draw(values_table(), os.path.join(ROOT, "docs", "coverage.svg"))


COMMANDS = [bounds, solvers, components, blocks, arrays, array_4x6, cube, testing, testing_solvers, testing_components]
COMMANDS += [values, values_extended, values_cpsat, tables, tests, figure]

if __name__ == "__main__":
    commands = {f.__name__.replace("_", "-"): f for f in COMMANDS}
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=commands, metavar="COMMAND")
    parser.add_argument("--threads", type=int, default=4, help="threads for parallel runs (default 4)")
    parser.add_argument("--limit", type=float, help="time limit in seconds for each run of a comparison or of values")
    arguments = parser.parse_args()
    os.makedirs(OUT, exist_ok=True)
    commands[arguments.command](arguments)
