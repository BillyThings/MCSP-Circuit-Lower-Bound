# A circuit lower bound for exact MCSP at threshold $n$

[Proof in PDF](MCSP-Proof.pdf) · [Read on GitHub](PROOF.md) · [LaTeX source](MCSP-Proof.tex) · [Lean statements](Audit/Final526.lean) · [Verification record](VERIFICATION.md)

Let $N=2^n$. Given the $N$-bit truth table of a Boolean function on $n$ variables, decide whether one circuit with at most $n$ gates computes the entire table. Write $G_n$ for the minimum number of gates needed to decide this predicate correctly on every table.

**Theorem.** Over the full binary basis $B_2$,

```math
\liminf_{n\to\infty}\frac{G_n}{2^n}\ge 2+\frac{1}{316}.
```

Equivalently, for each $\varepsilon>0$ and all sufficiently large $n$, every correct decider requires more than $(2+1/316-\varepsilon)2^n$ gates. The finite estimate retains an error term. The result gives a linear lower bound and leaves P versus NP open.

## Proof outline

Fix one minimum decider. Let $p$ count distinct table inputs feeding a gate other than XOR or XNOR directly. Write $E=G_n-2N+4$.

1. **Deletion.** Fixing a suitable set of inputs removes three gates per input. The lower bound on the remaining computation falls by two per input. A packing argument gives $p\le(2+12/t)E$, with $t$ tending to one.
2. **Signal counting.** Affine truth tables force the decider to use many signals. A Walsh orthogonality argument counts each shared operand once. This gives $N\le22E+21p+50D-64$, where $D=O(n\log n)$ bounds the generator description length.
3. **Combination.** Eliminating $p$ on this same circuit gives the limiting denominator $22+21(2+12)=316$. The [proof summary](PROOF.md) supplies the finite inequality and links the steps to Lean.

## Formal statements

| Result | Lean declaration |
| --- | --- |
| Acyclic circuit semantics | [`Dag526.Computes`](Audit/Dag526.lean#L23) |
| Deletion estimate | [`Select522.direct12`](Audit/Select522.lean#L49) |
| Signal estimate | [`Trade525.tradeoff`](Audit/Trade525.lean#L63) |
| Fixed-threshold lower bound | [`Final526.fixed`](Audit/Final526.lean#L12) |
| Lower limit for minimum size | [`Pass526.minimum_liminf`](Audit/Pass526.lean#L111) |
| Threshold supplied as input | [`Final526.full`](Audit/Final526.lean#L23) and [`Length526.variable_liminf`](Audit/Length526.lean#L70) |

Both generators and deciders may use all 16 binary Boolean operations, unrestricted fan-out and depth, repeated operands, a zero wire and an optional output complement. Gates are acyclic. A different decider is allowed at each length. [`Plain526.positive`](Audit/Plain526.lean#L67) checks the generator convention with ordinary inputs and an unsigned output at positive budgets for $n\ge1$. The conventions can differ at budget zero.

For the variable-threshold result, a decider receives $n+1$ extra bits and must be correct for each integer $0\le s\le 2^n$. Fixing these bits to $s=n$ gives the fixed problem. The same lower-limit coefficient holds per total input bit, with denominator $2^n+n+1$.

## Reproduce the checks

The toolchain and manifest pin Lean and Mathlib to version 4.19.0. With Git and Lean installed, run these commands in order from the repository root. Stop on any nonzero exit code.

```sh
lake exe cache get
lake build
lake env lean --exitOnPanic -DwarningAsError=true Verify.lean
lake env lean --exitOnPanic -DwarningAsError=true --run ReplayFinal.lean
```

`lake build` covers the original `MCSP613` library **and** the `Audit` library containing the final proof. The older name reflects an earlier coefficient. [Verify.lean](Verify.lean) prints the definitions, final theorem statements and axiom dependencies. [ReplayFinal.lean](ReplayFinal.lean) runs a separate replay in the same Lean kernel against imported external dependencies.

The [verification record](VERIFICATION.md) reports the following result from the prior Linux replay using cached dependencies. A fresh online build and a Windows run remain to be confirmed.

```text
PASS - 127 modules, 2802 distinct safe total declarations, 105 target theorems.
```

The replay checks the project declarations classified as safe and total. It excludes unsafe and partial declarations and rejects transitive axioms outside `propext`, `Classical.choice` and `Quot.sound`. External libraries remain trusted inputs to this replay. A pass still leaves the mathematical interpretation of the statements to the reader.

Optionally run `python CheckFinal.py` with Python 3.10 or newer and assertions enabled for finite examples and arithmetic checks. The Lean proof does not use the Python output.

## Independent review

The argument, Lean code and exposition were developed with generative AI assistance. The repository makes no claim of priority. Independent reproduction and review of the definitions are welcome.

When reporting a check, include the commit ID, platform, Lean version and first failing command or replay result. For a mathematical objection, identify the relevant declaration and explain the discrepancy or give a counterexample.
