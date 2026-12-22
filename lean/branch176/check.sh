#!/usr/bin/env bash
# Run from the extracted add-on inside a built v1.1 Lake environment.
set -eu
export LEAN_NUM_THREADS=1
export LEAN_PATH="${LEAN_PATH:?use lake env or the v1.1 LEAN_PATH}:$PWD/work"
mkdir -p work
lean --version
if [ "$#" -eq 0 ]; then
 set -- Radix Boxes Sparse System176 Rows176 Corner Point7 Last7 Normalize \
   Case0 Case2 Case7 Case8 Case9 Case10 Case12 SliceSystem SliceRows SliceData \
   Denominators Seven Joined Negative Corrupt Uni Rich Dense General Data176 Terminal Finish Matrix176 Finite176 Audit176
fi
for name in "$@"; do
 echo "Checking $name"
 lean -DElab.async=false -j1 -s32768 -o "work/$name.olean" "$name.lean" > "work/$name.log" 2>&1 || {
    cat "work/$name.log"
    exit 1
 }
 cat "work/$name.log"
 if [ "$name" = Audit176 ]; then
    if grep "depends on axioms:" "work/$name.log" | grep -Ev 'depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$'; then
      exit 1
    fi
    grep -Fq "'MF01.Fibre.strict176' depends on axioms:" "work/$name.log"
    grep -Fq "'MF01.Fibre.Matrix176.strictMatrix' depends on axioms:" "work/$name.log"
    grep -Fq "'MF01.Fibre.incompatible' depends on axioms:" "work/$name.log"
 fi
 if grep -Eq 'sorry|admit|Lean.ofReduceBool|Lean.trustCompiler|error:' "work/$name.log"; then
   exit 1
 fi
done
