# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Lower and Upper Detour Different-Distance Numbers of Sunlet Graphs (Alsinai and Ahmed, Problem 4.3)

## Original statement

    For $n\ge 3$, the sunlet $G=C_n\circ K_1$ is formed by attaching one new leaf to each vertex of the cycle $C_n$. For vertices $u,v$ of $G$, let $D_G(u,v)$ be the number of edges in a longest simple $u$–$v$ path, with $D_G(u,u)=0$.
    
    A detour different-distance set (DDD set) is a nonempty proper subset $S\subsetneq V(G)$ such that, for every $w\in V(G)\setminus S$, the distances $D_G(w,u)$ for $u\in S$ are pairwise distinct. A DDD set is maximal if no DDD set properly contains it. The lower and upper numbers $\mathrm{dd}_D(G)$ and $\mathrm{DD}_D(G)$ are the minimum and maximum cardinalities over these same inclusion-maximal DDD sets.
    
    Show that for every $n\ge 3$,
    $$
    \mathrm{dd}_D(C_n\circ K_1)=\mathrm{DD}_D(C_n\circ K_1)=2.
    $$
    In particular, there is an inclusion-maximal DDD set of size two, and every inclusion-maximal DDD set has that size.

## Source or original work

    Ammar Alsinai and Hanan Ahmed, Detour different-distance sets in graphs, arXiv:2611.26653v1 (2026), DOI 10.48550/arXiv.2611.26653. §4, p. 13, Problem 4.3, the sunlet clause. Definition 1.1 and the maximality convention are on pp. 1–2. Theorem 2.14(i), p. 9, already gives the triangle sunlet.

## Definitions and assumptions

    $n$ is an integer with $n\ge 3$. Each cycle vertex has its own pendant leaf.
