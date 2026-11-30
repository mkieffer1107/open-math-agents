# Explicit four-cycle versus star Ramsey witnesses

This collection gives 44 independently checkable lower bounds on the Ramsey number of a four-cycle versus a star with n leaves. It covers n = 147 through 170, n = 216, and n = 218 through 236. The graphs came from searches starting with finite projective-plane polarity graphs, followed by vertex selection and, for some orders, local edge changes. The six equalities below reproduce exact values by matching published upper bounds. The remaining rows give lower bounds.

| Star leaves | Witness vertices | Minimum degree | Exact Ramsey number |
| ---: | ---: | ---: | ---: |
| 148 | 160 | 12 | 161 |
| 150 | 162 | 12 | 163 |
| 152 | 164 | 12 | 165 |
| 154 | 166 | 12 | 167 |
| 170 | 183 | 13 | 184 |
| 226 | 241 | 15 | 242 |

Run `python3 verify.py` in this directory to reproduce `verified.tsv` from `graphs.json.gz`. The columns give the number of star leaves, witness order, edge count, minimum degree, witnessed lower bound and published upper bound. The checker records each unordered pair of endpoints of a two-edge path. A repeated endpoint pair would give a four-cycle. A graph on N vertices with minimum degree at least N−n has complement maximum degree at most n−1. Together these facts prove the lower bound N+1. For example, the graph with 245 vertices and 1,881 edges gives a lower bound of 246 for the 230-leaf star.

The upper column uses the general Parsons bound and Boza's improvement for even n with odd ceiling square root. Zhang, Chen and Cheng give general polarity-graph constructions in the same family. Earlier computational work on Left to Solve includes explicit graphs for smaller star orders. [Boza, *Exact Values and Bounds for Ramsey Numbers of C₄ Versus a Star Graph*](https://arxiv.org/abs/2409.12770) · [Zhang, Chen and Cheng, *Polarity graphs and Ramsey numbers for C₄ versus stars*](https://www.sciencedirect.com/science/article/pii/S0012365X1630406X) · [Earlier finite witnesses](https://github.com/jleguina/open-math-agents/tree/20aac5653aec618e7112b72413fc40564d75a44b/notes/Erdos552)

At the exact graph orders $k^2+ak$, an incidence representation in a plane of order $k+a$ extends to a polarity for sufficiently large $k$. The characteristic-two hub construction gives an infinite family whose adjacency incidences cannot be represented at that plane order. [Top-order rigidity and spectral counterexample](TopOrderPolarities.md)
