import MMAnd.Thm2
import MMAnd.Proj
import MMAnd.Gauss

/-! Axiom audit for the completed theorems. -/

-- Target 1: floor-chain lemma (both orientations) and projection lemma
#print axioms MMAnd.floor_chain_col'
#print axioms MMAnd.floor_chain_row
#print axioms MMAnd.floor_chain_col_ceil
#print axioms MMAnd.floor_chain_row_ceil
#print axioms MMAnd.projection_lemma
#print axioms MMAnd.projection_lemma_span
#print axioms MMAnd.projection_star
-- Target 2: circuit lemmas, agreement, density, Gaussian and rank bounds
#print axioms MMAnd.last_gate
#print axioms MMAnd.subst_lower
#print axioms MMAnd.sound_move
#print axioms MMAnd.Reach.sound
#print axioms MMAnd.LK_trS
#print axioms MMAnd.L_MM_eq
#print axioms MMAnd.agree_count
#print axioms MMAnd.agree_le_zero
#print axioms MMAnd.zero_count_eq
#print axioms MMAnd.finrank_preimage
#print axioms MMAnd.agree_bound
#print axioms MMAnd.gbinom_bounds
#print axioms MMAnd.card_rank_le
#print axioms MMAnd.eval_count
#print axioms MMAnd.finrank_rowAnn_add
#print axioms MMAnd.lemmaA
#print axioms MMAnd.lemmaB
-- Target 3: Theorem 2
#check @MMAnd.theorem2
#print axioms MMAnd.theorem2
