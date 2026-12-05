module

public import Erdos1162.ThreeLabelSteps
public import Erdos1162.UnrelatedLabelTriples

/-! Ranked chain partitions for the thirty-six triples of unrelated labels.

For each triple `τ(c)` of unrelated labels, the moves available with the three shears `s_0, s_1,
s_2` by its labels, together with the deletions and the target move, act on the thirty-two
positions of two-layer monomials by the step of `c`. Every move lowers the weight
`16 [ℓ upper] + |S(a)| + [0 ∈ S(a)]`, so reachability by words is a partial order on the positions.
For every `c` the table below lists at most seven chains of this order that cover the positions, so
the width of the order is at most seven. Each chain is listed from the element from which the
others are reached, together with a word of moves from each element to the next, the last word
being empty. The colour of a position is the number of a chain containing it and its rank is its
place in that chain, so a position reaches every position of the same colour and larger rank.

The table was found by a maximum matching in the bipartite graph of strict reachability, the
constructive proof of Dilworth's theorem, with a shortest word for each consecutive pair. Every
recorded word and the covering of all positions are checked by evaluation. -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.AlgebraicNormalForm

open BinaryHeadThreeTopPaths

/-- The table of ranked chain partitions: for each `c`, at most seven chains covering the
thirty-two positions, each listed in order as pairs of a position and the word of moves from it to
the next position of the chain, the last word being empty. -/
def rankedChainTable : Fin 36 → List (List (Fin (16 + 16) × List HeadMove)) :=
  ![-- 0: labels (1, 2, 4), 6 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.shear 0]),
        (13, [.deletion 2]), (9, [.deletion 0]), (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 0]), (1, [])],
       [(23, [.target]), (30, [.deletion 2]), (26, [.shear 0]), (11, [.deletion 3]), (3, [])],
       [(22, [.deletion 1]), (20, [.shear 0]), (5, [.target]), (12, [.deletion 3]), (4, [])],
       [(19, [.deletion 0]), (18, [.shear 2]), (6, [])],
       [(15, [.deletion 3]), (7, [.target]), (14, [.deletion 2]), (10, [.deletion 3]), (2, [])]],
    -- 1: labels (1, 2, 12), 6 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 1]), (6, [.deletion 1]), (4, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 0]),
        (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 2]), (26, [.shear 0]), (11, [.deletion 3]), (3, [])],
       [(22, [.deletion 2]), (18, [.deletion 1]), (16, [.shear 2]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(19, [.shear 2]), (15, [.deletion 1]), (13, [.deletion 3]), (5, [])],
       [(7, [.target]), (14, [.deletion 2]), (10, [.deletion 3]), (2, [])]],
    -- 2: labels (1, 4, 10), 6 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.deletion 0]), (20, [.deletion 2]),
        (16, [.shear 2]), (10, [.deletion 3]), (2, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 0]),
        (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 1]), (28, [.shear 0]), (13, [.deletion 3]), (5, [])],
       [(22, [.deletion 2]), (18, [.shear 1]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.shear 0]), (11, [.deletion 3]), (3, [])],
       [(15, [.deletion 3]), (7, [.target]), (14, [.deletion 1]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])]],
    -- 3: labels (1, 6, 10), 6 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.deletion 2]), (17, [.target]),
        (24, [.shear 0]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.shear 1]), (15, [.deletion 1]), (13, [.deletion 3]), (5, [])],
       [(23, [.target]), (30, [.deletion 1]), (28, [.deletion 3]), (20, [.shear 2]),
        (14, [.deletion 1]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(22, [.deletion 2]), (18, [.deletion 1]), (16, [.shear 1]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.shear 0]), (11, [.deletion 0]), (10, [.deletion 3]), (2, [])],
       [(7, [.deletion 2]), (3, [])]],
    -- 4: labels (1, 6, 12), 6 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.deletion 2]), (17, [.shear 2]),
        (13, [.deletion 0]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.shear 1]), (15, [.deletion 2]), (11, [.deletion 1]),
        (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 1]), (28, [.deletion 3]), (20, [.shear 0]), (5, [])],
       [(22, [.deletion 2]), (18, [.shear 2]), (14, [.deletion 2]), (10, [.deletion 3]), (2, [])],
       [(19, [.target]), (26, [.deletion 1]), (24, [.deletion 3]), (16, [.shear 1]),
        (6, [.deletion 1]), (4, [])],
       [(7, [.deletion 2]), (3, [])]],
    -- 5: labels (1, 10, 12), 6 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.deletion 2]), (17, [.shear 1]),
        (11, [.deletion 0]), (10, [.deletion 3]), (2, [])],
       [(27, [.deletion 1]), (25, [.deletion 3, .shear 2]), (13, [.deletion 2]), (9, [.deletion 3]),
        (1, [])],
       [(23, [.target]), (30, [.deletion 1]), (28, [.deletion 3]), (20, [.shear 1]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(22, [.deletion 2]), (18, [.shear 0]), (3, [])],
       [(19, [.target]), (26, [.deletion 1]), (24, [.deletion 3]), (16, [.shear 2]),
        (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(15, [.deletion 3]), (7, [.deletion 1]), (5, [])]],
    -- 6: labels (2, 4, 8), 7 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 0]), (6, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.shear 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 2]), (26, [.deletion 1]), (24, [.deletion 3]),
        (16, [.shear 2]), (8, [.deletion 3]), (0, [])],
       [(22, [.deletion 2]), (18, [.shear 2]), (10, [.deletion 3]), (2, [])],
       [(19, [.shear 2]), (11, [.deletion 3]), (3, [])],
       [(15, [.deletion 1]), (13, [.deletion 3]), (5, [])],
       [(7, [.target]), (14, [.deletion 1]), (12, [.deletion 3]), (4, [])]],
    -- 7: labels (2, 4, 9), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 2]), (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 2]), (15, [.deletion 3]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],
    -- 8: labels (2, 5, 9), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2]), (16, [.shear 1]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 1]),
        (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 1]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.shear 1]), (15, [.deletion 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],
    -- 9: labels (2, 9, 12), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 1]), (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 1]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 1]), (15, [.deletion 3]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],
    -- 10: labels (3, 4, 9), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.shear 0]),
        (15, [.deletion 3]), (7, [.target]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 1]), (20, [.shear 2]),
        (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],
    -- 11: labels (3, 5, 6), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2]), (16, [.shear 1]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 0]),
        (11, [.deletion 3]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 1]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.shear 1]), (15, [.deletion 1]), (13, [.deletion 2]),
        (9, [.deletion 3]), (1, [])]],
    -- 12: labels (3, 5, 9), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2]), (16, [.shear 2]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 1]),
        (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 2]), (15, [.deletion 2]),
        (11, [.deletion 3]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (7, [.target]), (14, [.deletion 3]),
        (6, [.deletion 1]), (4, [])]],
    -- 13: labels (3, 5, 14), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 2]),
        (24, [.shear 0]), (11, [.deletion 3]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.shear 2]), (15, [.deletion 1]),
        (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 1]), (20, [.deletion 2]),
        (16, [.shear 2]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (7, [.deletion 1]), (5, [.target]),
        (12, [.deletion 2]), (8, [.deletion 3]), (0, [])]],
    -- 14: labels (3, 6, 9), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.shear 0]),
        (15, [.deletion 3]), (7, [.target]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 1]), (20, [.shear 2]),
        (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],
    -- 15: labels (3, 6, 12), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.shear 0]),
        (15, [.deletion 1]), (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 0]),
        (11, [.deletion 1]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 1]), (20, [.shear 0]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.deletion 1]), (16, [.shear 0]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],
    -- 16: labels (3, 6, 13), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2]), (16, [.shear 2]), (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 0]),
        (11, [.deletion 3]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 2]),
        (15, [.deletion 0]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3, .shear 2, .deletion 3]), (7, [.deletion 1]),
        (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])]],
    -- 17: labels (3, 9, 12), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 0]), (7, [.target]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 0]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 1]), (15, [.deletion 1]),
        (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (11, [.deletion 1]),
        (9, [.deletion 3]), (1, [])]],
    -- 18: labels (3, 9, 14), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 0]), (7, [.deletion 1]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 2]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 1]), (15, [.deletion 1]),
        (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],
    -- 19: labels (3, 13, 14), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2, .shear 1]), (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.shear 2]), (15, [.deletion 2]),
        (11, [.deletion 3]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 1, .deletion 3]),
        (7, [.target]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 1]), (24, [.deletion 3]), (16, [.shear 1, .deletion 2]),
        (9, [.deletion 3]), (1, [])]],
    -- 20: labels (4, 9, 10), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 1]), (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 1]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 1]), (15, [.deletion 3]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],
    -- 21: labels (5, 6, 9), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2]), (16, [.shear 2]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 0]),
        (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 0]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.shear 0]), (15, [.deletion 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],
    -- 22: labels (5, 6, 10), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2]), (16, [.shear 0]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 0]),
        (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 0]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.shear 0]), (15, [.deletion 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],
    -- 23: labels (5, 6, 11), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 2]),
        (24, [.deletion 3]), (16, [.shear 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target, .shear 1]), (14, [.deletion 3]),
        (6, [.deletion 1]), (4, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 1]), (20, [.shear 2]),
        (15, [.deletion 1]), (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 0]), (7, [.deletion 1]), (5, [.target]),
        (12, [.deletion 2]), (8, [.deletion 3]), (0, [])]],
    -- 24: labels (5, 9, 10), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 1]), (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 0]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 0]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.shear 0]), (15, [.deletion 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],
    -- 25: labels (5, 9, 14), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2]), (16, [.shear 2]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 0]),
        (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 0]),
        (7, [.deletion 1]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(19, [.target]), (26, [.shear 0]), (15, [.deletion 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],
    -- 26: labels (5, 11, 14), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 1]), (15, [.deletion 1, .deletion 2]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 1]), (11, [.deletion 3]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 0]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 1, .shear 0]), (13, [.deletion 3]), (5, [.target]),
        (12, [.deletion 2]), (8, [.deletion 3]), (0, [])]],
    -- 27: labels (6, 9, 10), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 1]), (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 1]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 1]), (15, [.deletion 3]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],
    -- 28: labels (6, 9, 12), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 1]), (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 1]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 1]), (15, [.deletion 3]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],
    -- 29: labels (6, 10, 12), 6 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.deletion 2]), (17, [.shear 2]),
        (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.shear 0]), (15, [.deletion 2]), (11, [.deletion 3]), (3, [])],
       [(23, [.target]), (30, [.deletion 1]), (28, [.deletion 2]), (24, [.deletion 3]),
        (16, [.shear 0]), (6, [.deletion 1]), (4, [])],
       [(22, [.deletion 1]), (20, [.shear 1]), (14, [.deletion 1]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.deletion 1, .shear 1]), (10, [.deletion 3]),
        (2, [])],
       [(7, [.deletion 1]), (5, [])]],
    -- 30: labels (6, 10, 13), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2]), (16, [.shear 2]), (13, [.deletion 3]), (5, [.target]),
        (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]),
        (24, [.deletion 3, .shear 2, .deletion 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 2, .deletion 3]),
        (7, [.target]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3, .shear 2]), (15, [.deletion 2]), (11, [.deletion 3]),
        (3, [.target]), (10, [.deletion 3]), (2, [])]],
    -- 31: labels (6, 11, 12), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 2]),
        (24, [.deletion 3]), (16, [.shear 1]), (11, [.deletion 1]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.shear 2]), (13, [.deletion 3]),
        (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 1]), (20, [.shear 1]),
        (15, [.deletion 3]), (7, [.target]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.deletion 1, .shear 1, .deletion 3]),
        (3, [.target]), (10, [.deletion 3]), (2, [])]],
    -- 32: labels (6, 11, 13), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 2]),
        (24, [.deletion 3]), (16, [.shear 1]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.deletion 0, .shear 2]),
        (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 1]),
        (20, [.deletion 2, .shear 1, .deletion 1]), (9, [.deletion 3]), (1, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 2]), (15, [.deletion 3]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])]],
    -- 33: labels (7, 11, 13), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2, .shear 1, .deletion 1]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target, .shear 0]), (15, [.deletion 2]),
        (11, [.deletion 3]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.deletion 1]),
        (16, [.shear 0]), (7, [.target]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 1]), (24, [.deletion 3, .shear 2]), (13, [.deletion 3]),
        (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])]],
    -- 34: labels (9, 10, 12), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 0]), (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 0]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 0]), (15, [.deletion 3]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 0]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],
    -- 35: labels (11, 13, 14), 4 chains
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 2, .deletion 3]),
        (16, [.shear 0, .deletion 3]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3, .shear 1]),
        (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 1]), (20, [.shear 0, .deletion 3]),
        (7, [.target]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (15, [.deletion 2]),
        (11, [.deletion 1]), (9, [.deletion 3]), (1, [])]]]

/-- Every recorded word runs, under the step of `c`, from each position of a chain of the table to
the next, checked at every `c` and every chain. -/
private theorem isChain_rankedChainTable :
    ∀ (c : Fin 36) (k : Fin 7), ((rankedChainTable c).getD k []).IsChain fun p q =>
      runMoves (labelPositionStep (unrelatedTriple c)) p.2 p.1 = some q.1 := by
  decide +kernel

/-- Every position lies in one of the first seven chains of the table of `c`, checked at every `c`
and every position. -/
theorem exists_mem_rankedChainTable (c : Fin 36) (x : Fin (16 + 16)) :
    ∃ k : Fin 7, x ∈ ((rankedChainTable c).getD k []).map Prod.fst := by
  revert c x
  decide +kernel

/-- The colour `χ_c(x) ∈ Fin 7` of a position `x`: the number of a chain of the table of `c`
containing `x`. -/
noncomputable def chainColour (c : Fin 36) (x : Fin (16 + 16)) : Fin 7 :=
  Classical.choose (exists_mem_rankedChainTable c x)

/-- The rank `r_c(x)` of a position `x`: its place in the chain of colour `χ_c(x)`, counted from the
element from which the others of the chain are reached. -/
noncomputable def chainRank (c : Fin 36) (x : Fin (16 + 16)) : ℕ :=
  (((rankedChainTable c).getD (chainColour c x) []).map Prod.fst).idxOf x

/-- `y` is reached from `x` by a word of moves under the step of `c`. -/
private def Reaches (c : Fin 36) (x y : Fin (16 + 16)) : Prop :=
  ∃ w : List HeadMove, runMoves (labelPositionStep (unrelatedTriple c)) w x = some y

/-- Ranked chain partitions are realized by words: if `x` and `y` have the same colour and the rank
of `x` is at most that of `y`, some word of moves runs from `x` with result `y` under the step of
`c` on positions. -/
theorem exists_runMoves_eq_of_chainColour_eq {c : Fin 36} {x y : Fin (16 + 16)}
    (hcol : chainColour c x = chainColour c y) (hrank : chainRank c x ≤ chainRank c y) :
    ∃ w : List HeadMove, runMoves (labelPositionStep (unrelatedTriple c)) w x = some y := by
  -- reachability by words is transitive, since runs of concatenated words compose
  have : Trans (Reaches c) (Reaches c) (Reaches c) :=
    ⟨fun ⟨w, hw⟩ ⟨w', hw'⟩ => ⟨w ++ w', by rw [run_append, hw, Option.bind_some, hw']⟩⟩
  -- `x` and `y` lie in the chain of colour `χ_c(x)`, at the places given by their ranks
  have hx : x ∈ ((rankedChainTable c).getD (chainColour c x) []).map Prod.fst :=
    Classical.choose_spec (exists_mem_rankedChainTable c x)
  have hy : y ∈ ((rankedChainTable c).getD (chainColour c x) []).map Prod.fst := by
    rw [hcol]
    exact Classical.choose_spec (exists_mem_rankedChainTable c y)
  have hrank' : (((rankedChainTable c).getD (chainColour c x) []).map Prod.fst).idxOf x ≤
      (((rankedChainTable c).getD (chainColour c x) []).map Prod.fst).idxOf y := by
    refine le_of_le_of_eq hrank ?_
    rw [chainRank, hcol]
  have hchain := isChain_rankedChainTable c (chainColour c x)
  generalize (rankedChainTable c).getD (chainColour c x) [] = L at hx hy hrank' hchain
  -- along the chain every later position is reached
  have hpair : (L.map Prod.fst).Pairwise (Reaches c) :=
    ((List.isChain_map Prod.fst).mpr (hchain.imp fun ⦃p _⦄ h => ⟨p.2, h⟩)).pairwise
  rcases hrank'.lt_or_eq with hlt | heq
  · have h := List.pairwise_iff_getElem.mp hpair _ _ (List.idxOf_lt_length_of_mem hx)
      (List.idxOf_lt_length_of_mem hy) hlt
    rwa [List.getElem_idxOf, List.getElem_idxOf] at h
  · rw [(List.idxOf_inj hx).mp heq]
    exact ⟨[], rfl⟩

end Erdos1162.AlgebraicNormalForm
