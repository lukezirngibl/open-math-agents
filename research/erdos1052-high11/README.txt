Exponent-11 high-dyadic branch of Erdos 1052

HighElevenParents.lean is kernel checked with Lean 4.33.1 against the pinned
formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Only propext, Classical.choice and Quot.sound occur in its audited theorems.
It proves parent coverage for each simple prime p <= 2^35 other than 67 and
661, directly from the unitary-perfect hypotheses. Root-order lemmas are
by @jaredwilder, notes #223802 and #223811; the new coverage lemmas are by
@lukezirngibl, notes #229454 and #229455.

HighElevenSeedBound.lean is also kernel checked against the same pin.
HighElevenSeedBound.unitary_large_charged_seed proves directly from the
unitary-perfect hypotheses that the high-dyadic branch contains a charged
seed prime q > 10^14. The certificate has 970 residue-class rows, 93 explicit
seed-chain contradictions and 83 shared Lucas primality certificates.
The endpoint axioms are propext, Classical.choice and Quot.sound only.
The generated finite certificates are by @lukezirngibl; the root-order and
root-existence lemmas are credited to @jaredwilder in the source.
This is a partial result, not the requested uniform bound H3.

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

HighElevenBudgetObstruction.lean is kernel checked with the same pin and
only the permitted axioms. It gives the general 3^12-versus-3^11 budget
contradiction and excludes the prime seed 900981059485697 under the balance
and 3-not-in-simple-support hypotheses. This is the one numerical seed
below 10^15 whose successor closure survived the square/core/unique-source
checks; it is excluded by the 3-adic budget. The other new cases beyond
10^14 have not been certified in Lean, so no formal 10^15 bound is claimed.

The recorded forest run completed normally with UNRESOLVED at global
state 4123. The 10^18 refinement also left a numerical branch. Its prefix
is in unresolved-prefix.json, and forest-run.log records the calculation.
This is a clear remaining gap, not an existence example or a proof of H3.
