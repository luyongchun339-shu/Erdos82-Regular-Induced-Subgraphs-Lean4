# Regular induced subgraphs of prescribed order

**Yongchun Lu and Liying Kang** · [LaTeX source](./regular-induced.tex) · [Lean 4 formalization](./lean/)

Erdős, Fajtlowicz and Staton conjectured that every $n$-vertex graph contains a regular induced subgraph of superlogarithmic order. Howe, Huffman, Kohlmeyer and Kruer [reported a Lean proof](https://jenwin.io/#e82) of this conjecture.

We prove a stronger statement in which **the order can be prescribed**.

## Lean 4 formalization

The [Lean 4 project](./lean/) formalizes the main results of this paper. Start with [`Erdos82PFR.lean`](./lean/Erdos82PFR.lean#L126-L137) for the statements of Theorems 1.1, 1.2 and 1.4 and Corollary 1.3. The [manuscript guide](./lean/MANUSCRIPT.md) matches the paper’s numbered results to Lean declarations.

To reproduce the checks, run the [build commands](./lean/README.md#reproducing-the-checks) from the `lean/` directory. The project includes the [base verification log](./lean/verification.txt) and the [final verification log](./lean/verification-PFR.txt).

## Which orders are guaranteed?

[Theorem 1.1](./regular-induced.tex#L88-L98) shows that every sufficiently large $n$-vertex graph contains a regular induced subgraph on exactly $t$ vertices for every integer

$$
1 \le t \le c\log n \log^{\circ h}(\log n).
$$

Here $c>0$ and the integer $h\ge 1$ are absolute constants, and $\log^{\circ h}$ denotes the $h$-fold iterated natural logarithm. The common degree may depend on the graph and on $t$.

Why does prescribing the order matter? A regular graph can have gaps in the orders of its regular induced subgraphs. For example, the cycle $C_5$ is regular, yet deleting any one vertex leaves a path on four vertices.

## How much diversity remains when the degrees are fixed?

An $n$-vertex graph is $C$-Ramsey if every clique and every independent set has fewer than $C\log n$ vertices. Such graphs arise naturally here. For $t\le A\log n$, a clique or an independent set of order $t$ gives an immediate solution. If neither exists, the graph is $A$-Ramsey.

Fix $C,A\ge 1$. Let $G$ be a sufficiently large $C$-Ramsey graph on $n$ vertices and let $t\le A\log n$ be a sufficiently large integer. By [Theorem 1.2](./regular-induced.tex#L133-L145), there is an interval $I$ of $\Omega_{C,A}(t)$ consecutive integers such that **every** sequence of $t$ integers from $I$ with even sum occurs as the degree sequence of an induced subgraph of $G$.

Each such sequence has $\exp(\Omega_{C,A}(t^2))$ pairwise non-isomorphic realisations in $G$. In particular, this bound holds even when we fix **both the order and the common degree** by choosing the constant sequence $(d,\ldots,d)$ for any $d\in I$ with $td$ even.

## Guide to the proof

1. Start with [Figure 1 and Table 1](./regular-induced.tex#L212-L285) for an overview of the proof.
2. [Section 3](./regular-induced.tex#L411) derives the main results from Lemma 3.1. The key step is to count realisations by applying the lemma inside smaller induced subgraphs.
3. [Section 10](./regular-induced.tex#L2666) shows how the construction achieves the prescribed degrees on exactly $t$ vertices. On a first reading, consult Sections 4–9 as needed.
4. [Section 11](./regular-induced.tex#L2766) gives the quantitative bounds that lead to the iterated logarithm in Theorem 1.1.


## Further consequences of the method

Our method also gives the following refinements. We state them separately here because the extra parameter choices and technical estimates would lengthen the paper and make the main argument harder to follow.

### Avoiding prescribed pairs

Fix $0<\varepsilon<1$. The interval $I$ in [Theorem 1.2](./regular-induced.tex#L135-L143) can be chosen so that the theorem still holds if we subsequently forbid up to $n^{2-\varepsilon}$ unordered pairs of vertices. These pairs need not be edges. For every permitted choice of the deletion set, degree sequence and family of graphs, at least $\exp(-\eta t^2)\binom{n}{t}$ realisations satisfy all the original requirements and contain no forbidden pair. The constant $\gamma$ and the thresholds may also depend on $\varepsilon$.

### Regular induced subgraphs with small pairwise intersections

Let $N_t$ be the least $N$ such that every $N$-vertex graph has a regular induced subgraph of order exactly $t$. If $t\to\infty$ and $N_t=n^{o(1)}$, then in every $n$-vertex graph one can choose an integer $d$ and at least $n^{2-o(1)}$ sets of $t$ vertices such that each set induces a $d$-regular graph and any two sets meet in at most one vertex. The induced graphs may be isomorphic. This conclusion holds throughout the wider range below.

### A wider range and more realisations

Write $\ell_r(t)=\log^{\circ r}t$ and let $j$ be the tower height in [Lemma 3.1](./regular-induced.tex#L415-L422). The [proof of Theorem 1.4](./regular-induced.tex#L495-L508) takes $h=j+2$. Set $K=\ell_{j+1}(t)$ and fix $1/2<\beta<1$. For all sufficiently large $t$, the dichotomy in [Theorem 1.4](./regular-induced.tex#L195-L206), including its conclusion for $C$-Ramsey graphs, holds with

$$
n\ge \exp(t/K), \qquad M=\exp(-\beta t^2/K)\binom{n}{t}, \qquad g=1/\log t.
$$

Writing $L=\ell_{j+2}(t)$, we have $K=e^L$. Thus the bound on $t/\log n$ increases from $L$ to $e^L$, and the exponent in the counting bound improves from $-t^2/L^2$ to $-\beta t^2/e^L$.

In either alternative, the same lower bound $M$ holds if we also forbid up to $n^2\exp(-\beta t/K)$ pairs. We first fix the type of homogeneous set (clique or independent set) or the degree interval, and then allow the forbidden pairs to be chosen arbitrarily.

### A sharper bound for prescribed orders

Applying Lemma 3.1 directly gives

$$
\log N_t \le \left(\frac{1}{2}+o(1)\right)\frac{t}{\ell_j(t)}.
$$

Thus [Theorem 1.1](./regular-induced.tex#L88-L98) holds with $h=j$, saving two iterations of the logarithm compared with the proof via Theorem 1.4.
