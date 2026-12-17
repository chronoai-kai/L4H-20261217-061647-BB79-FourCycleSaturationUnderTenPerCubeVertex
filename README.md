# Sparse square-saturated spanning subgraphs of the cube

## Original statement

For every $d\ge1$, some $C_4$-saturated spanning subgraph of $Q_d$ has fewer than $10\cdot2^d$ edges.

## Source or original work

Johnson and Pinto prove this strict bound for every dimension in Theorem 3.

## Definitions and assumptions

For a finite simple graph with edge set $E$, a spanning edge set $F$ is saturated for a family $\mathcal C$ of forbidden edge sets if it contains none of them but adding any one missing host edge creates one. Write $\operatorname{sat}$ for the fewest edges in such an $F$. The cube $Q_d$ has binary words of length $d$ as vertices and edges between words differing in exactly one coordinate. Take all simple cycles of the specified length in this cube as $\mathcal C$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Saturation in the Hypercube

https://web.archive.org/web/20260615233059id_/https://openproblemgarden.org/op/saturation_in_the_hypercube

File SHA-256: aedef6b6262ed8bf21410e315ec896aab5bf647105d0ead0f8c8cd32c9a0b50d

Open Problem Garden, node 60002, Discussion, Johnson and Pinto on squares

Let $ Q_d $ denote the $ d $-dimensional hypercube. Saturation of $ 4 $-cycles in the hypercube has been studied by Choi and Guan [CG] who proved that $ \text{sat}(Q_d,C_4)\leq \left(\frac{1}{4} + o(1)\right)|E(Q_d)| $. This was drastically improved by Johnson and Pinto [JP] to $ \text{sat}(Q_d,C_4) < 10\cdot 2^d $. The saturation number for longer cycles in the hypercube is not known, though. The question above addresses this.
