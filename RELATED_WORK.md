# Related work and literature search

Search done on 14 December 2026 (web search engines, the IQOQI Open Quantum Problems page for
Problem 42, the Open Quantum Problems repository issues tagged F12 and its review of 10 December
2026, the README of n1stal/conjecture-lab). Google Scholar citation lists were **not** checked, and
no specialist was consulted. "Not found" below means not found within this scope.

## Known results on trivial reversible dynamics

| work | systems | composites covered |
|---|---|---|
| Gross, Müller, Colbeck, Dahlsten, PRL 104, 080402 (2010), arXiv:0910.1840 | boxworld (includes the square) | maximal tensor product |
| Al-Safi, Short, arXiv:1312.3931 | boxworld with differing systems | maximal tensor product |
| Al-Safi, Richens, NJP 17, 123001 (2015), arXiv:1508.03491 | dichotomic spaces; odd-sided polygons (appendix) | maximal tensor product |
| Masanes, Müller, Pérez-García, Augusiak (2014), arXiv:1111.4060 | Euclidean balls, continuous dynamics | all locally tomographic; only d = 3 interacts |
| Blore, Open Quantum Problems issue #101 (8 Dec 2026), Lean | cubes [−1,1]^d | **every** composite |
| Liu, issue #117 (10 Dec 2026) | two-disk spectators with a quantum system | minimal tensor product |
| **this repository** | regular n-gon × m-gon, n, m ≥ 4 | **every** composite |

Blore's issue states explicitly that it says nothing about other local systems, and the maintainer
noted that the open intermediate composites are restricted to other local systems. Polygons are
not mentioned there, on the IQOQI page, or in the F12 issues we read.

## Status of F12 itself

- Wang (issue #37, Nov 2026): counterexamples with reducible local spaces; F12 was restated for
  irreducible local state spaces.
- Nistal (conjecture-lab, 4 Dec 2026, Lean): two-disk counterexample with irreducible local cones;
  F12 is marked "Claimed solved" (the conjecture is false).

So this repository does not "solve" F12. It adds a family of irreducible systems (all regular
polygon pairs) for which correlating reversible dynamics is impossible in every composite, the same
kind of progress as Blore's cube result.

## Related, not overlapping

- Kolangatt et al., "Bipartite polygon models" (arXiv:2205.05415): entanglement classes of polygon
  composites, not reversible dynamics.
- Müller, Ududec (2012), arXiv:1110.3516: reversible computation and self-duality.
