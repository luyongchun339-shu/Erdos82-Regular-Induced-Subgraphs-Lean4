# Regular induced subgraphs of prescribed order

**Yongchun Lu and Liying Kang** · [LaTeX source](./regular-induced-ramsey-intro.tex)

Erdős, Fajtlowicz and Staton conjectured that every $n$-vertex graph contains a regular induced subgraph of superlogarithmic order. Howe, Huffman, Kohlmeyer and Kruer [reported a Lean proof](https://jenwin.io/#e82) of this conjecture.

We prove a stronger statement in which **the order can be prescribed**.

## Which orders are guaranteed?

[Theorem 1.1](./regular-induced-ramsey-intro.tex#L88-L98) shows that every sufficiently large $n$-vertex graph contains a regular induced subgraph on exactly $t$ vertices for every integer

$$
1 \le t \le c\log n\,\log^{\circ h}(\log n).
$$

Here $c>0$ and the integer $h\ge 1$ are absolute constants, and $\log^{\circ h}$ denotes the $h$-fold iterated natural logarithm. The common degree may depend on the graph and on $t$.

Why does prescribing the order matter? A regular graph can have gaps in the orders of its regular induced subgraphs. For example, the cycle $C_5$ is regular, yet deleting any one vertex leaves a path on four vertices.

## How much diversity remains when the degrees are fixed?

An $n$-vertex graph is $C$-Ramsey if every clique and every independent set has fewer than $C\log n$ vertices. Such graphs arise naturally here. For $t\le A\log n$, a clique or an independent set of order $t$ gives an immediate solution. If neither exists, the graph is $A$-Ramsey.

Fix $C,A\ge 1$. Let $G$ be a sufficiently large $C$-Ramsey graph on $n$ vertices and let $t\le A\log n$ be a sufficiently large integer. By [Theorem 1.2](./regular-induced-ramsey-intro.tex#L133-L145), there is an interval $I$ of $\Omega_{C,A}(t)$ consecutive integers such that **every** sequence of $t$ integers from $I$ with even sum occurs as the degree sequence of an induced subgraph of $G$.

Each such sequence has $\exp(\Omega_{C,A}(t^2))$ pairwise non-isomorphic realisations in $G$. In particular, this bound holds even when we fix **both the order and the common degree** by choosing the constant sequence $(d,\ldots,d)$ for any $d\in I$ with $td$ even.

## Guide to the proof

1. Start with [Figure 1 and Table 1](./regular-induced-ramsey-intro.tex#L212-L285) for an overview of the proof.
2. [Section 3](./regular-induced-ramsey-intro.tex#L411) derives the main results from Lemma 3.1. The key step is to count realisations by applying the lemma inside smaller induced subgraphs.
3. [Section 10](./regular-induced-ramsey-intro.tex#L2666) shows how the construction achieves the prescribed degrees on exactly $t$ vertices. On a first reading, consult Sections 4–9 as needed.
4. [Section 11](./regular-induced-ramsey-intro.tex#L2766) gives the quantitative bounds that lead to the iterated logarithm in Theorem 1.1.

## Building the manuscript

The source includes the bibliography and the TikZ figure. With a TeX distribution that includes `latexmk` and `pdfLaTeX`, run the following command from the repository root.

```sh
latexmk -pdf regular-induced-ramsey-intro.tex
```
