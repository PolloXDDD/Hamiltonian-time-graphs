# Cancellation in Hamiltonian time graphs

[Malay Dutta’s Conjecture 1](https://arxiv.org/abs/0812.3214v2) holds for every time graph of order $n$, every ordering of its missing edges, and every corresponding canonical basis **if and only if $n\le 5$**. For each $n\ge 6$, there is a counterexample. The [main theorem](HamiltonianTimeGraphs/Classification.lean) in Lean 4 reads

```lean
theorem cancellation_iff (n : ℕ) : Cancellation n ↔ n ≤ 5
```

The smallest counterexample has $n=6$. The strict tail sums the contributions from all later blocks. It is nonzero at both $m=1$ and $m=3$. At $m=1$ we get

$$
f^{(1)}(e_1)=1,\qquad
\sum_{i>1}f^{(i)}(e_1)=1,\qquad
\sum_{i\ge 1}f^{(i)}(e_1)=1+1=0.
$$

[Theorem 8](HamiltonianTimeGraphs/Cancellation.lean) still holds. Over $\mathbb F_2$, it gives the identity

$$
\sum_{i>m} f^{(i)}(e_m)=f^{(m)}(e_m).
$$

Even when every forbidden row of $g$ vanishes, both sides can equal one.

## Verifying the proof

The project pins both Lean and Mathlib to version 4.37.1. With [Elan](https://github.com/leanprover/elan) installed, run the following commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v HamiltonianTimeGraphs
```

[Audit.lean](Audit.lean) prints the main theorem statements and the axioms they depend on. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`. The Lean kernel verifies the finite computations. To recheck the project and its dependencies in an empty environment, run `lake env leanchecker --fresh HamiltonianTimeGraphs`.

## What the formalization covers

The formalization follows Sections 3 and 4 of [Dutta, arXiv:0812.3214v2, pp. 3–7](https://arxiv.org/pdf/0812.3214v2#page=3). Both the code and the example number vertices and time steps from zero. The enumeration of missing edges starts at one.

- [`Basic.lean`](HamiltonianTimeGraphs/Basic.lean) defines an edge as a triple $(a,b,t)$. A permutation $p$ uses this edge when $p(t)=a$ and $p(t+1)=b$. The coordinates for triples $(a,a,t)$ are always zero, so omitting them only removes empty blocks.
- The edge-incidence vector is $T(p)$. The pair-incidence vector is given by $T_P(p)(e,e')=T(p)(e)T(p)(e')$. The space $H_P^n$ is the span of all $T_P(p)$, and the diagonal projection is $P(g)(e)=g(e,e)$. The support condition requires $g(e,e')=0$ for **every** $e\notin G$ and **every** $e'$.
- [`Filtration.lean`](HamiltonianTimeGraphs/Filtration.lean) requires the enumeration to list every missing edge exactly once. The level of $p$ is the smallest $i$ for which $G_i$ admits $p$.
- [`Basis.lean`](HamiltonianTimeGraphs/Basis.lean) requires the basis vectors to be linearly independent. At each stage, the vectors chosen so far must span $H^n(G_i)$. The permutations themselves index the basis. Since each scalar is zero or one, it suffices to specify the set $A$ of indices with coefficient one.

## A counterexample you can check by hand

### The graph and the vector

The table lists the allowed pairs $(a,b)$ at each time step. Together they give the 17 edges of [`G`](HamiltonianTimeGraphs/ExampleData.lean).

| Time | Allowed pairs |
|---:|---|
| 0 | $(1,2),(3,2),(4,2),(5,2)$ |
| 1 | $(2,3),(2,5)$ |
| 2 | $(3,1),(4,1),(4,3),(4,5),(5,1)$ |
| 3 | $(3,0),(5,0)$ |
| 4 | $(0,1),(0,3),(0,4),(0,5)$ |

Add the following four edges first, in order.

$$
e_1=(3,5,2),\quad e_2=(1,0,4),\quad
e_3=(5,1,3),\quad e_4=(2,4,1).
$$

The remaining missing edges can appear in any order. A string such as `423501` represents the permutation $(4,2,3,5,0,1)$. Let $Y$ be the set of ten permutations below and let $g=\sum_{p\in Y}T_P(p)$.

```text
124305  124503  324105  324501  325104
423105  425103  523104  524103  524301
```

Only two forbidden edges occur in $Y$. For each such edge, the row $g(e,\cdot)$ is the sum of the vectors $T(p)$ for the permutations listed alongside it.

| Forbidden edge | Permutations that use it |
|---|---|
| $(2,4,1)$ | `124305`, `124503`, `324105`, `324501`, `524103`, `524301` |
| $(1,0,3)$ | `324105`, `325104`, `423105`, `425103`, `523104`, `524103` |

In each row, the indicated edge occurs six times and every other edge used by those permutations occurs twice. All counts are even, so the **entire row** vanishes. The projection $P(g)$ equals one on exactly four edges.

$$
(3,2,0),\quad (5,2,0),\quad (0,3,4),\quad (0,5,4).
$$

### The canonical basis and its coefficients

The graph $G$ has no Hamiltonian path. In $G_3$, the second position must contain 2, and the third and fourth positions must each contain either 3 or 5. The only allowed transition between those two positions is $3\to5$. Filling the remaining positions without repeating vertices gives exactly the paths `123504`, `423501`, and `423510`. The first two already appear in $G_1$. The third requires $e_3$.

The table lists seven vectors of a [canonical basis](HamiltonianTimeGraphs/ExampleBasis.lean) in the order in which they are added. Each pivot is an edge of the current path that no earlier path uses. This proves linear independence.

| Block | Path | Pivot | Coefficient |
|---:|---|---|---:|
| 1 | `123504` | $(3,5,2)$ | 0 |
| 1 | `423501` | $(0,1,4)$ | 1 |
| 3 | `423510` | $(5,1,3)$ | 1 |
| 4 | `324510` | $(3,2,0)$ | 1 |
| 4 | `524301` | $(5,2,0)$ | 1 |
| 4 | `124503` | $(0,3,4)$ | 1 |
| 4 | `124305` | $(0,5,4)$ | 1 |

Before block 4, the selection already includes every available path. From block 4 onward, extend the independent set at each stage with paths admitted by the current graph until their vectors span its space. `Filtration.complete_basis` proves that a full basis satisfying these requirements exists. All remaining coefficients are zero.

Let $A$ be the set of six paths with coefficient one. The sum of their incidence vectors equals one on exactly the four edges listed above for $P(g)$. Hence

$$
P(g)=\sum_{p\in A}T(p),\qquad
g_c=g-\sum_{p\in A}T_P(p),\qquad P(g_c)=0.
$$

Linear independence guarantees that these are the coefficients of the canonical expansion. The [block calculations](HamiltonianTimeGraphs/Counterexample.lean) show where cancellation fails. An active path is one with coefficient one.

| $m$ | Active path in block $m$ using $e_m$ | Only active path in a later block using $e_m$ | Strict tail |
|---:|---|---|---:|
| 1 | `423501` | `423510` | 1 |
| 3 | `423510` | `324510` | 1 |

In particular, $v(f^{(1)})=1$, so block 1 is not a cycle.

### Why the choice of basis matters

The condition $P(g_c)=0$ forces only the diagonal to vanish. In this example, $g_c(e_1,e_3)=1$ cancels the contribution of `423510` to that entry of $g$.

The identity

$$
T(324501)=T(423501)+T(423510)+T(324510)
$$

lets us choose `324501` in place of `324510` in block 4 while keeping the same pivot. With this choice, all four active paths belong to block 4. The strict tail then vanishes for every $m$, with the same graph $G$, vector $g$, and ordering of the missing edges.

[`BasisChoice.lean`](HamiltonianTimeGraphs/BasisChoice.lean) verifies both choices. It also shows that, in the original basis, the last active block has no lift supported on $G$ because $f^{(4)}(e_3)=1$.

## Why the threshold is exact

**For $n\le5$**, fix any edge of a permutation. We can choose a second edge of the same path, possibly the first edge itself, so that the two edges determine all but at most one position. Bijectivity determines any remaining position. If the first edge is forbidden, the corresponding entry of the matrix $g$ isolates the path’s coefficient in a linear combination of pair-incidence vectors and forces it to be zero. Thus $P(g)\in H^n(G)$, and linear independence confines all nonzero coefficients to block zero. [`Small.lean`](HamiltonianTimeGraphs/Small.lean) also proves that $P(g)\in H^n(G)$ suffices for cancellation at any order.

**For $n\ge6$**, start with the counterexample of order six. To increase the order by one, prepend a compulsory vertex 0 and increase the original time indices and vertex labels by one. The source of the original first edge determines the new first edge. This defines a [linear transformation](HamiltonianTimeGraphs/Padding.lean) on edge-incidence and pair-incidence vectors that preserves the support condition and commutes with $P$. In [`PaddingBasis.lean`](HamiltonianTimeGraphs/PaddingBasis.lean), the shifted missing edges are added first. This preserves the original blocks and allows the basis to be completed. Each counterexample therefore yields one of the next order.

This result determines exactly when the proposed cancellation holds. It does not settle $\mathrm P$ versus $\mathrm{NP}$.
