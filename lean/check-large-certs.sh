#!/bin/bash
# Checks the certificates of the eight large models one at a time and prints their axioms.
# Each needs up to 100 s and 21 GB of memory in the kernel (about 8 minutes in all), so they are
# not part of `lake build`, which would check them in parallel.
set -e
cd "$(dirname "$0")"
for m in V8 V27_a15 V28_a13 II34 II35 III1 III12 III13; do
  echo "== $m  $(date '+%H:%M:%S')"
  lake build Arithmetica.Cert.Models.$m
done
lake build Arithmetica.Cert.ModelsLarge
echo "== axioms  $(date '+%H:%M:%S')"
lake env lean AxiomsLarge.lean
