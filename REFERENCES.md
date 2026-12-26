# Sources and credits

- V. Kuperberg, [On pseudo-polynomials divisible only by a sparse set of primes and α-primary pseudo-polynomials](https://doi.org/10.1016/j.jnt.2022.04.006), Journal of Number Theory 241 (2022), 531–541. We use the published Definition 1.6 and Conjecture 1.7.
- É. Delaygue and T. Rivoal, [On primary pseudo-polynomials (around Ruzsa's conjecture)](https://arxiv.org/abs/2102.01534v2), especially Theorem 1(i) and the discussion of prime sets in Section 3.
- C. Shen, [Ruzsa's conjecture on congruence-preserving sequences](https://hexagonmath.org/2612.05857v1), Hexagon preprint, version 1. The uniform cutoff strategy, minimal minors, denominator control, selection of primes and comparison of two residue digits are important antecedents. The paper in this repository specifies the adaptations.

## Code provenance

Shen's [Lean development, revision d3faece8142e](https://github.com/churuishen01-eng/ruzsa-conjecture-lean/tree/d3faece8142ece3ce8a99d5e1f3927209d3bdd4b) was consulted. An earlier working copy used the finite-difference proof from that repository. [Power.lean](Kuperberg/Power.lean) retains the statement of the estimate and proves it by a new binomial-sum argument. The dependency graph does not import Shen's theorem. No license to Shen's repository is granted here.

References in source comments to earlier internal projects refer to intermediate work on the same family of problems. No such external checkout is needed.

The verification harness [Replay.lean](verification/Replay.lean) adapts the Lean 4.37.1 LeanChecker program. Its notices and the [upstream license](verification/LeanChecker-LICENSE.txt) are retained.
