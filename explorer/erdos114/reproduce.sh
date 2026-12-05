#!/usr/bin/env bash
# Independent re-check of Teng Zhang's Lean proof of Erdős #114 (arXiv:2611.12830).
# Needs elan, ~16 GB RAM, ~25 GB disk. Total CPU time is roughly 15-20 hours on 4 cores.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
git clone https://github.com/zhangteng2000/ehp-lemniscate-verification-20261108 ehp
cd ehp && git checkout f40d41fa0a73b47d19f36574ed06c0fab387b5f1 && cd lean
lake exe cache get
# The SepticFineStrips/LargeTop files need ~5-7 GB each; build them one at a time first,
# otherwise 4 parallel jobs run out of memory on a 16 GB machine.
for f in EHP/Certificates/Generated/SepticFineStrips/LargeTop/*.lean; do
  lake build "$(echo "${f%.lean}" | tr / .)"
done
lake build EHP
# Our own statement, written with Mathlib notions only (do not add `import Mathlib`:
# with ~4,700 extra modules that exceeds a 20,000 open-file limit).
lake env lean -DautoImplicit=false "$HERE/OurCheck.lean"
# Kernel replay of every EHP module (one leanchecker process per module, 2 at a time).
find EHP -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort | \
  xargs -P 2 -I{} sh -c 'lake env leanchecker {} >/dev/null && echo "{} ok" || echo "{} FAIL"' > replay.txt
grep -c ' ok$' replay.txt; ! grep FAIL replay.txt
