# Primary pseudo-polynomials on sets of primes of positive lower density

**Guoyu Wen** · Lean 4.37.1 · [中文说明](README.zh-CN.md) · [Paper](paper/Guoyu-Wen.pdf) · [Verify locally](VERIFY.md)

Let $P$ be a set of primes with positive lower density in the following sense:

$$
\beta=\liminf_{x\to\infty}\frac{1}{x}\sum_{p\in P,\,p\le x}\log p>0.
$$

If an integer sequence satisfies $a_{n+p}\equiv a_n\pmod p$ for every $p\in P$ and every $n\ge0$, and
$\limsup_{n\to\infty}|a_n|^{1/n}< e^\beta$, then a single polynomial in $\mathbb Q[T]$ agrees with the sequence at every nonnegative integer. The density need not converge. When it does, the theorem gives [Kuperberg's Conjecture 1.7](https://doi.org/10.1016/j.jnt.2022.04.006).

## Check the statement

[Statement.lean](verification/Statement.lean) expands the prime sum and iterated differences in the theorem. [Main.lean](Kuperberg/Main.lean) assembles the proof. The declarations retain the namespace `DirectionSeven` used during development.

| Declaration | Conclusion |
| --- | --- |
| `DirectionSeven.truncation` | The initial differences vanish beyond a fixed index, giving a polynomial. |
| `DirectionSeven.positive_liminf` | The theorem with natural-number cutoffs. |
| `DirectionSeven.real_cutoff` | The theorem with real cutoffs and simultaneous divisibility of the entire tail for arbitrarily large primes from the same set. |

With [elan](https://github.com/leanprover/elan), Git and Python 3.10+ installed, run these commands from the repository root:

```sh
lake exe cache get
lake build
lake env python3 verification/check.py
```

The last command compiles all 24 project modules in a fresh directory, checks axiom reports and the explicit statement, and replays declarations with the same Lean kernel over Mathlib. See [VERIFY.md](VERIFY.md) for scope and resource notes.

## Reading the proof

1. [Rows](Kuperberg/Rows.lean) and [Power](Kuperberg/Power.lean) use the original rows of a minor for divisibility and their binomial transforms for the growth bound.
2. [Minimal](Kuperberg/Minimal.lean), [Denominator](Kuperberg/Denominator.lean) and [Recurrence](Kuperberg/Recurrence.lean) construct a recurrence and bound the common denominator.
3. [Falling](Kuperberg/Falling.lean) and [Grid](Kuperberg/Grid.lean) use a falling factorial and a count of pairs of lattice points to obtain rational splitting.
4. [Selection](Kuperberg/Selection.lean) returns to the prescribed prime set. [ShiftDescent](Kuperberg/ShiftDescent.lean) and [Tail](Kuperberg/Tail.lean) constrain the last nonzero difference modulo a selected prime.

The proof builds on [Churui Shen's preprint](https://hexagonmath.org/2612.05857v1). See [sources and credits](REFERENCES.md) and [AI use](AI-USE.md). The paper's examples and endpoint construction in Section 9 are outside this Lean theorem. Independent mathematical review is welcome.

Original code is provided under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for scope and third-party notices. The paper is separate from the code license.
