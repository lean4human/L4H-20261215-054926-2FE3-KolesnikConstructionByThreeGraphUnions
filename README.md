# Kolesnik construction by three graph unions

## Original statement

Every such graph can be built from single edges by repeatedly taking the union of three graphs, each pair meeting at exactly one vertex and the three meeting vertices being distinct.

## Source or original work

Dubin and Peled, arXiv 2612.01128v1, page two. Dubin and Peled attribute this construction to Brett Kolesnik, reference 22.

## Definitions and assumptions

Let $G$ be a simple graph on $n\ge3$ vertices with $2n-3$ edges. Suppose all missing edges can be added one at a time, each completing a new four vertex clique.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On the structure of minimally weakly saturated graphs for cliques

https://arxiv.org/pdf/2612.01128v1

File SHA-256: 51c21ee4707a66bd6eb135613aa00a86d2664fbfb0854def745dc75ebb2b794b

p. 2, Kolesnik construction by three graph unions

As observed by Kolesnik [22], every such graph can be built from single edges
by repeatedly taking the union of three graphs. At each step, each pair of the three
graphs meets in exactly one vertex, and the three intersection vertices are distinct.
