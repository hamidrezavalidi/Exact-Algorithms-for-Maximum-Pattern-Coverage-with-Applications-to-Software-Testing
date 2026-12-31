#!/bin/bash
# Compiles the three solvers. Needs g++ 11 or newer and a processor with AVX2.
set -e
cd "$(dirname "$0")/src"
for solver in general column column_extended; do
    g++ -O3 -march=native -std=c++17 -pthread -fno-strict-aliasing -w $solver.cpp -o $solver
    echo "built src/$solver"
done
