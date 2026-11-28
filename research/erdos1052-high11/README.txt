Exponent-11 high-dyadic branch of Erdos 1052

HighElevenParents.lean is kernel checked with Lean 4.33.1 against the pinned
formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Only propext, Classical.choice and Quot.sound occur in its audited theorems.
It proves parent coverage for each simple prime p <= 2^35 other than 67 and
661, directly from the unitary-perfect hypotheses. Root-order lemmas are
by @jaredwilder, notes #223802 and #223811; the new coverage lemmas are by
@lukezirngibl, notes #229454 and #229455.

The Python files are EXPLORATORY, NOT LEAN CERTIFICATES. They do not prove H3.
They use exact rational arithmetic, SymPy 1.14.0, the stripped factor
8192/6561, and the eight-charge budget after removing the six forced primes.
ElevenHighSeeds.py numerically excludes all eligible charged seed primes
up to the requested bound. The forest scripts currently use its numerical
10^15 bound, remove one charged root, and explore a seven-charge forest.
Their cost bounds and finite enumerations still require formal proofs.
The branch/refinement algorithm builds on @masonhargrave's exponent-13
OddBranchCertificateMinimal.py; this is a separate exponent-11 adaptation.

From the repository root with SymPy installed:
  mkdir -p .oma/research
  python3 research/erdos1052-high11/ElevenHighSeeds.py 1000000000000000
  python3 research/erdos1052-high11/ExploreHighElevenForest.py 1000000

Unresolved branches and node limits are reported honestly. No exact-target
proof or reduction is submitted from these exploratory programs.
