# A circuit lower bound for exact MCSP at threshold $n$

*Proof summary for the Lean 4 formalisation* · [Typeset PDF](MCSP-Proof.pdf) · [LaTeX source](MCSP-Proof.tex) · [Theorem statements](Audit/Final526.lean)

**Abstract.** We study the Minimum Circuit Size Problem (MCSP) for truth tables of $n$-variable Boolean functions at gate budget $n$. Over the full binary basis, deciding this predicate requires at least $(2+1/316-o(1))2^n$ gates. The proof combines simultaneous gate deletion with a count of the signals required on affine truth tables.

## 1. The decision problem

Let $N=2^n$, let $T\colon\lbrace 0,1\rbrace^n\to\lbrace 0,1\rbrace$ be a truth table and write $|C|$ for the number of gates in a circuit $C$. Define

```math
f_n(T)=1 \quad\Longleftrightarrow\quad
\exists C\ \bigl[\,|C|\le n \ \text{ and }\quad
\forall x\in\{0,1\}^n,\ C(x)=T(x)\,\bigr].
```

The *generator* $C$ may depend on $T$ and must work at every address. A *decider* must compute $f_n$ correctly on every table. Let $G_n$ be its minimum size, which exists because a finite lookup circuit suffices.

**Circuit model.** Both circuits are finite, acyclic and deterministic. The basis $B_2$ allows all 16 binary Boolean functions at unit cost, arbitrary depth and fan-out, repeated operands, a zero wire and a complemented output. Signs on inputs can be absorbed into gate operations. Each length may have its own decider.

**Theorem 1 (fixed threshold).** For every $\varepsilon>0$ there exists $n_0$ such that for all $n\ge n_0$, every circuit of size $g$ computing $f_n$ satisfies

```math
g>\left(2+\frac{1}{316}-\varepsilon\right)2^n.
```

Equivalently,

```math
\boxed{\displaystyle \liminf_{n\to\infty}\frac{G_n}{2^n}\ \ge\ 2+\frac{1}{316}.}
```

**Proof idea.** In a minimum decider, let $p$ count the distinct table inputs that feed gates other than XOR or XNOR directly. Fixing selected inputs removes three gates apiece while the residual lower bound falls by only two. This limits $p$. Conversely, a small $p$ forces the circuit to use many parity outputs. Counting these outputs even when they share operands gives the second estimate. Eliminating $p$ yields $316=22+21\cdot14$ in the limit.

**Formal model.** One graph is fixed for all inputs. Acyclicity gives unique gate values and permits topological sorting without changing size. Padding with unused gates converts a generator of at most $n$ gates to one with $n$ slots.

**Lean** · [`Dag526.Computes`](Audit/Dag526.lean#L23) · [`Dag526.acyclic_unique`](Audit/Dag526.lean#L135) · [`Dag526.iff_ordered`](Audit/Dag526.lean#L167) · [`Pad526.yes_iff`](Audit/Pad526.lean#L118) · [`MCSP613.minG_spec`](MCSP613/Existence.lean#L123) · [`Final526.fixed`](Audit/Final526.lean#L12) · [`Pass526.minimum_liminf`](Audit/Pass526.lean#L111)

## 2. First destinations under restriction

For the two estimates assume $n\ge112$. Let $Q$ be the largest power of two with $7Q^2\le n$, and set $t=(1-1/Q)^2$. Label addresses by cells of a $Q\times Q$ grid. A set $J$ is *admissible* if some row and some column both avoid its labels.

**Lemma 1 (residual size).** The labels can be chosen so that, for every admissible $J$ and either bit $b$, any circuit correct on all tables satisfying $T(x)=b$ for $x\in J$ has at least $2(N-|J|)-4$ gates.

*Proof.* Put $m=N-|J|$. Complementing a table preserves generator size. A decider can absorb this input change into its operations, so it suffices to consider $b=0$. A table's *support* is the set of addresses where its value is one.

**Witnesses.** Identify each axis of the grid with binary vectors of length $\log_2 Q$. Since $7Q^2\le n$, we may assign a pair of vectors to each address coordinate, using every pair at least seven times. Label an address by the XOR of the pairs at its one-coordinates. For any two addresses, one can flip the same coordinate in both, sending the first into the reserved row and the second into the reserved column. Even after excluding six coordinates, a copy of the required pair remains.

The small-support lemmas use this freedom to construct two settings of the remaining entries for any free pair at Hamming distance one, two or three. As the pair runs through $00,10,01,11$, the verdicts in those settings are respectively

```math
(1,0,0,1) \qquad\text{and}\qquad (1,0,0,0).
```

**First destinations.** Each free input matters. A singleton support is accepted, but adjoining a second address at distance at least four makes it a rejected pair. The reserve supplies such a free partner for every address. Prune unused gates and count one use per distinct consuming gate, plus one for the output. Starting at a free input, stop at the first wire with at least two uses or at the output. Otherwise follow the sole consumer. The stopping wire, possibly the input itself, is the *first destination*.

If a pair at distance at most three shared a destination, all influence of those entries would pass through their first meeting gate. In either setting above both inputs matter, so the paths to that gate and the dependence of the verdict on its output can only copy or complement a bit. Its truth table would have to realise both patterns up to signs. The first pattern always has two ones under these changes. The second has either one or three.

Call an input *hidden* if setting it alone to one leaves its destination unchanged from the empty support. A shared destination requires distance at least four. Since the empty and singleton supports are accepted and the pair is rejected, both inputs are hidden. Three routes cannot share a destination. At their last merge two would enter through one operand, hiding a change that must be detected against the third.

Setting hidden inputs with distinct destinations to one, with all other entries zero, preserves acceptance. Indeed, an earliest changed stopping wire could receive a change from only one selected input along its unbranched path. That input alone leaves the wire unchanged. This is the selection lemma.

**Lean** · [`MCSP613.reserve_rich`](MCSP613/Reserve.lean#L56) · [`MCSP613.witnesses_exist`](MCSP613/SmallYes.lean#L106) · [`MCSP613.NoProof.small_no`](MCSP613/SmallNo.lean#L50) · [`MCSP613.close_separate`](MCSP613/TwoPaths.lean#L60) · [`MCSP613.no_three`](MCSP613/ThreePaths.lean#L33) · [`MCSP613.invisible_select`](MCSP613/Selection.lean#L75)

**Doubled destinations.** Hidden inputs at distinct destinations have distance at most three. Among three such inputs some pair has distance one, since Hamming parity leaves only $(2,2,2)$ and $(2,3,3)$ up to order if all distances exceed one. The small-support lemmas exclude both. Suppose there are two doubled destinations and a hidden input $x$ at a third. Choose $y$ from one double and $z$ from the other, both at distance at least two from $x$. This is possible because the two members of a double are at distance at least four.

Then $y,z$ are adjacent. The mate of $y$ must be within distance one of $x$, since otherwise it too would be adjacent to $z$, placing the two mates at distance at most two. Hence $y$ is at distance three from $x$, and likewise $z$. They have the same Hamming parity, contradicting adjacency. This rules out a third double.

There are at least $m-2$ destinations and at least $m-3$ branches. If $k$ gates remain, the $m+k$ active wires each need a use, and each branch needs one more. Counting gate operands and the output gives

```math
m+k+(m-3)\le 2k+1,\qquad k\ge 2m-4. \quad\square
```

**Lean** · [`GroupAudit.circuit_rules`](Audit/GroupAudit.lean#L75) · [`GroupMetric.Rules.two_doubles`](Audit/GroupMetric.lean#L129) · [`UniformAudit.arbitrary`](Audit/UniformAudit.lean#L70)

## 3. Simultaneous gate deletion

Fix a minimum decider and set $E=G_n-2N+4$. Call XOR and XNOR *parity gates*. Call a table input *raw*. Let $p$ count the distinct raw inputs read by at least one nonparity gate.

**Lemma 2 (deletion estimate).** We have $E\ge0$ and

```math
t(p-2E)\le12E. \tag{1}
```

*Proof.* Lemma 1 with no pins gives $E\ge0$. Every gate of a minimum decider depends on both operands, since a unary operation can be absorbed into other gates or the output sign. Each nonparity gate therefore has one exceptional input pair on which its value differs from the other three. Fixing a raw operand away from that pair makes the gate constant. Two further gates reading the input or the forced gate may then become unary or constant. A second possibility is that one successor simplifies and a predecessor used only by the forced gate becomes redundant. The local deletion lemma proves that a triple exists unless the input has a sole consumer, that gate has a sole successor and no predecessor is private to it.

**Exceptions.** Let $X$ be the exception set, $d$ the number of doubles and $v$ the number of distinct first destinations other than the output. Thus $v\ge N-d-1$. For the unrestricted table, five hidden inputs would occupy exactly four destinations. Indeed, each Hamming parity meets at most two destinations by the adjacency argument above, and two doubles exclude a third hidden destination. Thus there would be one double and no mixed-parity destination. Another input of the same parity at a different destination would be at distance two from both members of the double, forcing their distance to be four.

At distance four a separate construction gives the pattern $(0,1,1,0)$, incompatible with the empty-background pattern $(1,1,1,0)$ at a shared meeting gate. Thus at most four inputs are hidden.

**Lean** · [`MCSP613.corner_exists`](MCSP613/Corner.lean#L58) · [`Pool521.shape`](Audit/Pool521.lean#L150) · [`ExtraContext.five_pair`](Audit/ExtraContext.lean#L64) · [`FourLift520.four_all`](Audit/FourLift520.lean#L66) · [`Budget520.hidden_four`](Audit/Budget520.lean#L67)

**Counting uses.** The supply lemma assigns each exception to a consumer of a branch outside the $v$ reserved destinations, unless the input is hidden and alone at its destination. At most $4-2d$ inputs qualify for this exemption. Each consumer of a branch has at most one other operand. After one use per active wire and one extra per reserved branch, at most $G_n+1-N-v$ extra uses remain. A branch with $r\ge2$ uses has $r\le2(r-1)$. Thus

```math
|X| \le 4-2d+2(G_n+1)-2N-2v \le 2E.
```

**Lean** · [`Supply520.missed_count`](Audit/Supply520.lean#L128) · [`PinLedger.weighted`](Audit/PinLedger.lean#L100) · [`Budget520.twice`](Audit/Budget520.lean#L94)

**Disjoint triples.** Let $P$ consist of the direct inputs outside $X$. Assign each a forcing bit and a removable triple. Join candidates whose triples intersect. By the incidence lemma every nonempty induced subgraph has a vertex with at most five neighbours. Successive removal and reverse colouring give six colours.

Choose a colour, a forcing bit, a reserved row and a reserved column. Keep matching candidates outside both reserved lines. Each candidate survives exactly $(Q-1)^2$ of the $12Q^2$ choices. Some selection $J$ therefore has $12|J|\ge t|P|$.

Pin $J$ to the common bit. Its triples are disjoint, and the simultaneous deletion lemma composes their substitutions in circuit order. Lemma 1 applies even to a redesigned residual circuit. Thus

```math
G_n-3|J|\ge 2(N-|J|)-4,\qquad |J|\le E.
```

Since $|P|\ge p-2E$, we have $t(p-2E)\le t|P|\le12|J|\le12E$, proving (1). □

**Lean** · [`Checked521.integrated`](Audit/Checked521.lean#L34) · [`Incidence522.six`](Audit/Incidence522.lean#L290) · [`Select522.select12`](Audit/Select522.lean#L42) · [`Joint521.union_correct`](Audit/Joint521.lean#L88) · [`Select522.direct12`](Audit/Select522.lean#L49)

## 4. How many signals must be used?

Partition the $G_n=M+F+L$ gates into $M$ parity gates with a raw operand, $F$ other parity gates and $L$ nonparity gates. The $M$ outputs and the $p$ direct inputs are called *ports*. Put

```math
D=1+(n+1)\bigl(4+2\lceil\log_2(2n+2)\rceil\bigr).
```

**Lemma 3 (signal estimate).** For the same minimum decider,

```math
N\le22E+21p+50D-64. \tag{2}
```

*Proof.* Each generator gate needs four operation bits and two wire indices. An extra record for the output and one sign bit give at most $2^D$ accepted tables.

Freeze one operand per nonparity gate at an accepted table. The resulting circuit is affine over $\mathbb F_2$. Fixing the chosen wire values and output imposes at most $L+1$ affine constraints. Induction on the gates shows that every solution is accepted by the original circuit. Hence $2^{N-L-1}\le2^D$, or

```math
S=L+1+D-N\ge0. \tag{3}
```

**Lean** · [`MCSP613.gate_count`](MCSP613/Signals.lean#L31) · [`MCSP613.yes_bound`](MCSP613/Base.lean#L108) · [`Sparse524.sparse_count`](Audit/Sparse524.lean#L173) · [`Trade524.nonneg`](Audit/Trade524.lean#L16)

**A fixed cut.** Treat the ports as independent inputs to the remaining circuit. A table $T$ produces the port vector $z$ exactly when

```math
z=AT\oplus h(z).
```

Here $A$ is linear over $\mathbb F_2$. Its rows record a single raw input or the XOR of two raw inputs. The remaining contributions, including signs, form $h(z)$. Choose at most $N$ rows determining $AT$ and let $q$ count the unselected rows. Thus $M+p-q\le N$. Adding any element of $\ker A$ to one accepted table preserves its ports and verdict. Thus $|\ker A|\le2^D$. There are at most $2^{M+p-q}$ possible images, each with $|\ker A|$ preimages, giving

```math
N+q\le M+p+D. \tag{4}
```

The cut lemma chooses the determining rows together with at most $2q$ marked coordinates of $h$. If $h(z)$ and $h(z')$ agree there, their difference lies in the image of $A$. To see the construction, regard two-input rows as edges between addresses. Flipping a whole connected component preserves these rows and toggles all its single-input rows. Among $k$ single-input rows in one component, only one is needed once the edge rows are known. If $k\ge2$, marking all variable contributions there costs at most $k\le2(k-1)$. A lone single-input row can be corrected freely. Two-input rows have constant side contributions. The selected rows may be reduced further to a basis of at most $N$ rows, which only increases the allowance $2q$.

**The backward trace.** Consider $T_{a,b}(x)=a\cdot x\oplus b$ over $\mathbb F_2$. These affine tables are accepted because an accumulator starting at zero can add each selected address bit in one gate and complement the output if $b=1$. For each such probe, trace backwards from the output and the wires supplying the marked contributions, stopping at ports. At a nonparity gate away from its exceptional pair, one mismatching operand suffices to force its value. Otherwise request both operands. Agreement on the reached ports $R$ preserves the verdict and the marked contributions.

Fix a probe $T$ with ports $z$. For every $y$ with $(Ay)|_R=0$, put $z'=z\oplus Ay$. By the cut lemma, choose $w$ as a function of $z'$ so that

```math
Aw=h(z)\oplus h(z').
```

Then $T\oplus y\oplus w$ realises $z'$ and is accepted. This assignment is injective in $y$, since the table recovers $z'$, hence $w$ and then $y$. There are at least $2^{N-|R|}$ choices of $y$ and at most $2^D$ accepted tables, so $|R|\ge N-D$. This holds for each probe even though the set $R$ may vary.

Let $j$ count all nonparity gates missing their exceptional pair on the probe. Each visited internal gate adds at most one net request, and a missed gate adds none. There are at most $1+2q$ starting wires. Consequently

```math
|R|+j\le1+2q+F+L,\qquad j\le\delta:=S+2q+F. \tag{5}
```

**Lean** · [`Repair524.precise_cut`](Audit/Repair524.lean#L238) · [`Lift524.rank_count`](Audit/Lift524.lean#L242) · [`Lift524.reached_count`](Audit/Lift524.lean#L215) · [`Trace525.trace_forces`](Audit/Trace525.lean#L145) · [`Reach525.reach_bound`](Audit/Reach525.lean#L147) · [`MCSP613.probe_yes`](MCSP613/Affine.lean#L28)

**Fixed predictions.** The exceptional pair of each nonparity gate specifies a fixed demand at each operand. Block ports that are starting wires or feed one of the $F$ internal parity gates. Let $U$ count unblocked ports with no demand and $C$ count ports with conflicting demands. Omit the union of these two sets and the blocked ports, and denote its size by $O$. All other ports have a fixed prediction, independent of the probe. Then

```math
O\le1+2q+2F+U+C,\qquad C\le3S.
```

For the second bound, a conflicting port feeds two distinct nonparity gates. Freezing that one wire covers both gates in the argument for (3), saving one condition. Remove all candidate wires incident to either gate and repeat. Each step removes at most three candidates, and (3) permits at most $S$ such savings.

Let $w_0$ count incorrect predictions on a probe. A reached wrong port must be requested by a missed gate, which requests only one operand. The $U$ unused ports are never reached. Each wrong port is therefore either unreached or charged to a distinct missed gate. Hence $U+w_0+|R|\le M+p+j$. Since $M+p-q\le N$, we get

```math
w_0\le B:=q+D+\delta-U. \tag{6}
```

**A shared operand.** Take $(a,b)$ uniformly. For a signal $f$ put $H(f)=\tfrac12\Pr_a[f(a,0)\ne f(a,1)]$. Give an omitted port weight $1/2$ and a predicted port weight $3e/2$, where $e$ is its error probability. Consider the predicted parity outputs with a common gate output $u$ as their other operand. They have the form

```math
f_i=T_{a,b}(x_i)\oplus u(a,b)\oplus c_i.
```

Here $c_i$ is a fixed sign bit. The $x_i$ are distinct, since duplicates up to sign could be merged. For two or more outputs the common $u$ cancels in $f_i\oplus f_j$, leaving a balanced bit. Thus $e_i+e_j\ge1/2$ for $i\ne j$. Summing over pairs gives $\sum_i e_i\ge k/4$ for $k$ outputs. Put $V_i=2e_i(1-e_i)$. Then $V_i\le e_i+1/8$, whence $\sum_i V_i\le\tfrac32\sum_i e_i$.

Define $\phi(a)=\bigl((-1)^{u(a,0)}-(-1)^{u(a,1)}\bigr)/2$ and use the normalised Walsh coefficients $\widehat\phi(x)=\mathbb E_a[\phi(a)(-1)^{a\cdot x}]$. Averaging first over $b$ gives

```math
(1-2e_i)^2=\bigl(\mathbb E_{a,b}(-1)^{f_i}\bigr)^2=\widehat\phi(x_i)^2.
```

Since $1/2-V_i=(1-2e_i)^2/2$, orthogonality at the distinct $x_i$ gives

```math
\sum_i\left(\frac12-\frac32 e_i\right)
\le\sum_i\left(\frac12-V_i\right)
=\frac12\sum_i\widehat\phi(x_i)^2
\le\frac12\mathbb E_a\phi(a)^2=H(u). \tag{7}
```

For one consumer, $H(f_1)+H(u)=1/2$ and $H(f_1)\le e_1$, giving the same bound. Thus the contribution of $u$ is counted once, regardless of fan-out.

**Lean** · [`Clash524.clash_bound`](Audit/Clash524.lean#L97) · [`Requests525.requests`](Audit/Requests525.lean#L13) · [`Reach525.missing_bound`](Audit/Reach525.lean#L270) · [`Layout523.layout_exists`](Audit/Layout523.lean#L228) · [`Walsh523.sharp_bound`](Audit/Walsh523.lean#L154) · [`Group525.group`](Audit/Group525.lean#L54)

**Summing the weights.** Direct inputs and parity outputs with two raw operands are balanced over the probes. Each has weight at least $1/2$, and omitted ports have exactly this weight. Summing (7) over suppliers therefore bounds $(M+p)/2$ by the total port weight plus the sum of $H$ over all gate outputs.

By (6) the total weight is at most $O/2+3B/2$. A predicted signal that changes when $b$ is flipped must be wrong at one offset, so the sum of $H$ over ports is at most $O/2+B$. Direct inputs account for $p/2$ of this. The nonparity outputs contribute at most $\delta$ by (5), since a change requires missing the exceptional pair at one offset. The $F$ other parity gates contribute at most $F/2$. Thus

```math
\frac M2+p\le O+\frac52B+\delta+\frac F2.
```

Substitute the bounds on $O,C,B,\delta$ and collect terms. Using (4) for the second line gives

```math
\begin{aligned}
M+2p+3U&\le 2+23q+12F+13S+5D,\\
N+p+3U&\le 2+22q+12F+13S+6D.
\end{aligned}
```

Since $G_n=M+F+L$, equations (3) and (4) imply $q+F+S\le E+p+2D-3$. Substitution gives

```math
N+10F+9S+3U\le22E+21p+50D-64.
```

Dropping the nonnegative terms on the left proves Lemma 3. □

**Lean** · [`Price525.ports`](Audit/Price525.lean#L96) · [`Trade525.charge`](Audit/Trade525.lean#L13) · [`Trade525.full`](Audit/Trade525.lean#L46) · [`Trade525.tradeoff`](Audit/Trade525.lean#L63)

## 5. Proof of Theorem 1

The same $p$ occurs in (1) and (2). Since $t>0$, (1) gives $p\le(2+12/t)E$. Substitution into (2) yields

```math
N-50D+64\le\bigl(22+21(2+12/t)\bigr)E=(64+252/t)E.
```

Every correct decider has $g\ge G_n$. Recalling $E=G_n-2N+4$, we obtain

```math
\frac gN\ \ge\ 2-\frac4N+
\frac{1-(50D-64)/N}{64+252/t}. \tag{8}
```

As $n\to\infty$, we have $Q\to\infty$, $t\to1$ and $D/N\to0$. In particular, the coefficient multiplying $E$ tends to

```math
22+21(2+12)=64+252=316.
```

Thus the right side of (8) tends to $2+1/316$. For every fixed $\varepsilon>0$, it eventually exceeds $2+1/316-\varepsilon$, uniformly in the choice of decider. This proves Theorem 1. □

**Lean** · [`Pass526.eliminate`](Audit/Pass526.lean#L16) · [`Pass526.minimum`](Audit/Pass526.lean#L24) · [`Pass526.ratio`](Audit/Pass526.lean#L32) · [`Pass526.floor_tend`](Audit/Pass526.lean#L56) · [`Final526.fixed`](Audit/Final526.lean#L12)

## 6. Consequences and verification

**Finite bounds.** The loss in (8) matters. For finite $n$ the denominator $64+252/t$ exceeds $316$. Indeed, the integer sequence $\lceil(2+1/316)2^n\rceil-1$ satisfies the finite lower estimate while lying strictly below $(2+1/316)2^n$. This is a numerical example only. The theorem leaves open whether the exact endpoint holds for all sufficiently large $n$.

The following finite bounds hold at the fixed threshold $s=n$.

| Address length | Gate bound | Lean declaration |
| ---: | ---: | --- |
| $n\ge 112$ | $513g\ge1027N$ | [`Finite525.all112`](Audit/Finite525.lean#L23) |
| $n\ge 1{,}792$ | $351g\ge703N$ | [`Finite525.all1792`](Audit/Finite525.lean#L36) |
| $n\ge 1{,}835{,}008$ | $317g\ge635N$ | [`Final526.finite317`](Audit/Final526.lean#L70) |

**Corollary 1 (threshold supplied as input).** Suppose a circuit also receives an $(n+1)$-bit binary integer $s$. For every table and every $0\le s\le 2^n$, it must accept exactly when some generator of at most $s$ gates computes the table. Its behaviour at other codes is unrestricted. Let $H_n$ be the minimum size of such a circuit. Then

```math
\liminf_{n\to\infty}\frac{H_n}{2^n+n+1}\ge 2+\frac1{316}.
```

*Proof.* Fix the threshold bits to the encoding of $n$. These constants can be absorbed into the consuming operations without adding gates. The resulting circuit computes $f_n$, so $H_n\ge G_n$. Divide by $N+n+1$ and use $N/(N+n+1)\to1$. □

This argument uses one valid threshold. It gives no corresponding claim for each other fixed threshold. Both conclusions are linear lower bounds and leave P versus NP open.

**Lean** · [`Endpoint526.finite_bound`](Audit/Endpoint526.lean#L27) · [`Exact526.has_slice`](Audit/Exact526.lean#L56) · [`Pins526.fix`](Audit/Pins526.lean#L76) · [`Length526.variable_liminf`](Audit/Length526.lean#L70) · [`Final526.full`](Audit/Final526.lean#L23)

### Checking the formalisation

This paper summarises the proof in the accompanying Lean 4 project. The cited declarations supply the detailed combinatorial lemmas and finite case checks. The repository pins Lean and Mathlib to version 4.19.0. From the repository root, run

```sh
lake exe cache get
lake build
lake env lean --exitOnPanic -DwarningAsError=true Verify.lean
lake env lean --exitOnPanic -DwarningAsError=true --run ReplayFinal.lean
```

The verification script displays the definitions, theorem statements and axiom dependencies. The replay checks safe, total project declarations using the same Lean kernel and trusted external imports. The [verification record](VERIFICATION.md) reports the transitive axioms as $\,\mathtt{propext}$, $\mathtt{Classical.choice}$ and $\mathtt{Quot.sound}$.

**Acknowledgement.** The development of the argument, Lean code and exposition involved generative AI assistance.
