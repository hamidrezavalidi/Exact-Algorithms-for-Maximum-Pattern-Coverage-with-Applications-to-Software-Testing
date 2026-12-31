# Results

`python3 verify.py` checks all files in this folder.

| File | Content |
|---|---|
| `values.csv` | Largest pairwise coverage for 226 combinations of a system and a number of tests, and how each value was proved |
| `suites/SYSTEM-N.txt` | An optimal suite of N tests, one test per line, values in the order of the parameters |
| `arrays.csv` | All optimal prime arrays and cubes up to symmetry. Rows are separated by spaces, and the nine rows of a cube are listed layer by layer |
| `cpsat_server.csv` | Best suite and upper bound of CP-SAT after three hours on 16 threads, for the hardest values |
| `logs/` | Task lists of the long runs |

**Proofs in `values.csv`.** *Trivial bound* means that the suite covers, for each pair of parameters, as many value pairs as N tests allow. *Extended column solver* refers to the bounds explained in [`docs/extended_bounds.md`](../docs/extended_bounds.md). The value for *spinv* with three tests was proved in 1.7 hours by an earlier version of the column solver. The current version does not finish this case in two hours.

**Logs.** A run is divided into tasks, and some tasks were divided further into pieces. Each line gives the task, the piece, the number of pieces of this task, the search nodes, and the best value found, or -1 if the threshold was not reached. A proof for threshold *t* is complete if every piece of every task is listed with -1.

| Log | Statement | Nodes |
|---|---|---:|
| `array_4x6_proof_111` | no 4 by 6 array contains 111 primes | 868,718,114 |
| `array_4x6_list_110` | all arrays with 110 primes | 1,358,702,616 |
| `array_5x5_proof_117` | no 5 by 5 array contains 117 primes | 4,561,632,847 |
| `array_5x5_proof_117_without_conflict_bound` | the same, weaker bounds | 123,177,258,511 |
| `array_5x5_list_116` | all arrays with 116 primes | 7,616,079,945 |
| `cube_proof_83` | no cube contains 83 primes | 374,685,095,501 |
| `cube_proof_83_without_conflict_bound` | the same, weaker bounds | 2,424,001,587,033 |
| `cube_list_82_without_conflict_bound` | all cubes with 82 primes | 3,250,784,594,578 |

The logs were written by earlier versions of the general solver, without the block bound. `run.py` repeats the runs with the current version.
