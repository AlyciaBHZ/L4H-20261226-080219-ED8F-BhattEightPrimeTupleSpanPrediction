# What the prime tuples conjecture predicts for the span of a later cluster

## Original statement

Arrange the primes in increasing order. For a positive integer $d$, split the list precisely at the gaps greater than $d$. Each maximal block is a cluster. Its span is its last prime minus its first, with span $0$ for a singleton. Number the clusters from $1$.

Assume that every finite set of nonnegative integers omitting a residue class modulo each prime has arbitrarily large translates consisting entirely of primes. For $d=8$, there then exists a cluster after the first with span at least $188$.

## Source or original work

Jwalin Bhatt records the prediction from the Hardy and Littlewood prime tuples conjecture. Venkateshwar Reddy Jambula supplies the upper bound.

## Definitions and assumptions

Only the implication is at issue. The assumption ranges over all finite sets of offsets.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Jwalin Bhatt on the span of a maximal cluster of consecutive primes with gaps at most eight

https://raw.githubusercontent.com/oeis/oeisdata/faa633fea89877e0ae9f325dad0f9609bc33431e/seq/A400/A400690.seq

Paper 6b2f5474fe0c2a492ddaa624 / 6 / root

SHA-256: 36c4c684b47f761de7518e72f2d2dd63b60b8e686940832e029ffb54d06aaa44

Jwalin Bhatt, OEIS A400690, revision twenty six, lines five and six, second sentence of the comment, prediction under the prime tuples conjecture.

%N A400690 Span of the n-th maximal cluster of primes with consecutive gaps at most 8.
%C A400690 Whether a later cluster has span >111 remains unresolved here. The Hardy-Littlewood prime-tuples conjecture predicts later clusters with span at least 188, based on an admissible pattern with gaps at most 8. Later spans are even, so equality with the initial span is impossible.
