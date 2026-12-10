# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Qi–Cui–Xu Open Problem 2 on long dependency cycles and irreducibility

## Original statement

    For every integer $k\ge 3$, does there exist an $m\times n$ augmented bipartite graph $G=(S,T,E_1\cup E_2)$, with $m\ge n\ge 2$ and $E_1\ne\varnothing$, that satisfies simplicity (S) and conditions (W1), (W2′) and (W3), has no complementary pair of 2-edges, and contains a directed cycle of length $k$ in its dependency graph, such that the associated doubly simple biquadratic form $P_G$ is irreducible?
    
    For a nondegenerate 2-edge $e=((i,j),(u,v))$, meaning $i\ne u$ and $j\ne v$, its opposite cells are $(i,v)$ and $(u,j)$. Two nondegenerate 2-edges are complementary if the halves of one are exactly the opposite cells of the other. The dependency graph has the nondegenerate 2-edges as vertices. For distinct vertices $e$ and $f$, it has an arc $e\to f$ if both opposite cells of $e$ are occupied and one is a half of $f$. A directed cycle of length $k$ consists of $k$ distinct vertices with an arc from each vertex to the next, including the arc from the last back to the first.
    
    For $x\in\mathbb R^m$ and $y\in\mathbb R^n$, define
    $$
    P_G(x,y)=\sum_{(i,j)\in E_1}(x_i y_j)^2+
    \sum_{((i,j),(u,v))\in E_2}(x_i y_j+x_u y_v)^2.
    $$
    Irreducibility means $\operatorname{SOS}(P_G)=|E_1|+|E_2|$. Here $\operatorname{SOS}(P_G)$ is the minimum number of squares in a representation of $P_G$ by arbitrary real bilinear forms, with equality for all $x$ and $y$.
    
    The dimensions may depend on $k$. This formulation concerns general augmented bipartite graphs. The limited variant additionally requires $|E_1|=z(m,n)$. Here $z(m,n)$ is the maximum size of a $C_4$-free 1-edge set on the grid.

## Source or original work

    Liqun Qi, Chunfeng Cui and Yi Xu, A Weak Condition for Limited Augmented Zarankiewicz Numbers, arXiv:2607.07071v4 (2026). §9, Open Problem 2, “Further weakening of W2”, printed and PDF p. 32.

## Definitions and assumptions

    The row and column vertex sets are $S=[m]$ and $T=[n]$. A 1-edge is a cell in $S\times T$. A 2-edge has two distinct cells as its halves. A cell is occupied if it is a 1-edge or the half of a 2-edge.
    
    - (S) The halves of any 2-edge are disjoint from $E_1$ and from the halves of every other 2-edge.
    - (W1) The bipartite graph on $E_1$ contains no 4-cycle.
    - (W2′) The opposite cells of a nondegenerate 2-edge cannot both belong to $E_1$.
    - (W3) For each vertex-disjoint pair of edges $e,f$ with at least one 2-edge, at least one cell of $(R(e)\times C(f))\cup(R(f)\times C(e))$ is unoccupied. Here $R(e)$ and $C(e)$ are the rows and columns incident to $e$.
