# Exact Algorithms for Maximum Pattern Coverage with Applications to Software Testing

[![License: MIT](https://img.shields.io/badge/license-MIT-2f6db5.svg)](LICENSE)
![C++17](https://img.shields.io/badge/C%2B%2B-17-2f6db5.svg)
![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B-2f6db5.svg)

Exact solvers, instances, and certified results for **maximum pattern coverage**: assign a symbol to every cell so that the total reward of the patterns that occur is as large as possible. Each pattern pays once, no matter how often it occurs.

The main application is **software testing**. Given a configurable system and a budget of *N* tests, which tests cover the most pairs of parameter values? The solvers answer this question with a proof of optimality.

<p align="center">
  <img src="docs/coverage.svg" width="860" alt="Largest pairwise coverage against the number of tests for six software systems">
</p>
<p align="center"><em>Certified optimal coverage of six real systems, from one test to full coverage.</em></p>

## Results

| | |
|---|---|
| **Software testing** | 226 certified optimal values for 24 real systems, seven of them up to full coverage |
| **Prime arrays** | Optimal arrays for twelve sizes up to 5 × 5 and 4 × 6, with all optimal solutions |
| **Prime cube** | No 3 × 3 × 3 cube contains 83 primes, and exactly nine contain 82 |

An optimal suite for every value, all optimal arrays, and the logs of the long runs are in [`results/`](results).

## Quick start

Linux with g++ 11 or newer, Python 3.10 or newer, and a processor with AVX2.

```bash
bash build.sh             # compile the three solvers
python3 get_models.py     # download the 24 software models
python3 verify.py         # check all stored results, a few seconds
```

Find four tests for the model *spins* that cover the most value pairs:

```console
$ src/column models/spins 4
OPT 560
0 1 1 0 0 0 0 0 0 0 0 0 1 0 1 0 0 0
...
```

## Repository

| Path | Content |
|---|---|
| [`src/general.cpp`](src/general.cpp) | General solver for maximum pattern coverage |
| [`src/column.cpp`](src/column.cpp) | Column solver for pairwise software testing |
| [`src/column_extended.cpp`](src/column_extended.cpp) | Column solver with additional bounds, explained in [`docs/extended_bounds.md`](docs/extended_bounds.md) |
| [`instances/`](instances) | Generators for prime arrays and software models |
| [`baselines/`](baselines) | Models for Gurobi, CP-SAT, and toulbar2 |
| [`tests/`](tests) | Random tests against complete enumeration |
| [`results/`](results) | Certified values, optimal solutions, and logs |
| [`run.py`](run.py) | Reproduces the experiments |
| [`verify.py`](verify.py) | Checks the stored results without a solver |

## Using the solvers

### Column solver

```bash
src/column MODEL N
```

`MODEL` is the path of a model without the extensions `.model` and `.constraints`. The output is the largest number of value pairs that *N* valid tests can cover, followed by one test per line. `src/column_extended` is called in the same way and accepts `--jobs THREADS`.

### General solver

```bash
python3 -m instances.prime_array 4 4 p44
src/general p44.txt -t 64 -o $(cat p44.ord) -s p44.sym -F 0 -A 8                # is 64 possible?
src/general p44.txt -t 63 -o $(cat p44.ord) -s p44.sym -F 0 -A 8 -H | sort -u   # list all solutions with 63
```

`COMPLETE best 63` reports a proved optimum. `COMPLETE best -1` means that no assignment reaches the threshold.

| Option | Meaning |
|---|---|
| `-t VALUE` | threshold, only assignments with at least this value are searched |
| `-H` | list all assignments that reach the threshold |
| `-o LIST` | order in which the cells are fixed |
| `-s FILE` | symmetries, one permutation of the cells per line |
| `-C FILE` | clauses that every assignment must satisfy |
| `-F 0 -A DEPTH` | search with tables and look-ahead pricing, about half the number of cells, at most 8 |
| `-c LENGTH -j THREADS` | divide the search into tasks of this prefix length and use several threads |
| `-R 4 -G 4` | split long tasks automatically |
| `-f FILE` | log of completed tasks, the same command continues an interrupted run |

An instance is a text file. The first line gives the numbers of cells, patterns, and witnesses, the second line the number of symbols of every cell. Every other line is one witness, a way in which a pattern can occur:

```
PATTERN REWARD LENGTH  CELL SYMBOL  CELL SYMBOL ...
```

All numbers start at zero. The formats of the other files are described in [`instances/mpc.py`](instances/mpc.py).

## Reproducing the experiments

`python3 run.py COMMAND` runs an experiment and writes its results to `out/`. The comparisons need `pip install -r requirements.txt` and a Gurobi license.

| Experiment | Command | Time |
|---|---|---:|
| Table 1, root bounds | `bounds` | 10 minutes |
| Table 2, comparison on prime arrays | `solvers` | 1.5 hours |
| Table 3, contribution of the bounds | `components` | 5 hours |
| Section 6.4, block bound | `blocks` | 35 minutes |
| Table 4, optimal arrays | `arrays` | 10 minutes |
| Table 4, 4 × 6 array | `array-4x6 --threads 60` | 5 minutes |
| Table 4, cube | `cube --threads 60` | 3.5 hours |
| Table 5, column solver | `testing` | seconds |
| Table 5, other solvers | `testing-solvers` | 2 hours |
| Table 6, contribution of the bounds | `testing-components` | 5 minutes |
| Certified values | `values`, `values-extended`, `values-cpsat` | 1 hour, 5 minutes, 1 day |
| Random tests | `tests` | 1 minute |

Times refer to four threads unless stated otherwise. The command `values` stops each case after 60 seconds, and `--limit 7200` also repeats the hardest ones. Runs with one thread reproduce the node counts exactly. With automatic splitting, node counts vary by a few percent.

## Software models

The models were published by Cohen, Dwyer, and Shi (2008) and by Segall, Tzoref-Brill, and Farchi (2011). `get_models.py` downloads them from the [AutoCCAG](https://github.com/chuanluocs/AutoCCAG) repository of Luo et al. (2021). They are not part of this repository.

## Citation

```bibtex
@misc{Validi2026,
  author = {Hamidreza Validi},
  title  = {Exact Algorithms for Maximum Pattern Coverage with Applications to Software Testing},
  year   = {2026},
  url    = {https://github.com/hamidrezavalidi/Exact-Algorithms-for-Maximum-Pattern-Coverage-with-Applications-to-Software-Testing}
}
```

## License

[MIT](LICENSE)
