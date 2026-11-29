import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H2.R3
-- Credit: @cwilkus1-bit
-- Pure affine geometry: the polynomial hypotheses are not used.
-- If v1 (or v2) were on line[p, q], the line through p and v1 (or q and v2) would sit inside line[p, q],
-- putting w on it. If v1 = v2, then p and q both lie on the line through w and v1, so w lies on line[p, q].

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3.H1 := by
  intro F p q v1 v2 w _ _ hpq _ _ _ hwv1 _ hw hw1 hw2
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [← h] at hw2
    have hp : p ∈ line[ℝ, w, v1] := by
      have hc := collinear_insert_of_mem_affineSpan_pair hw1
      rw [hc.affineSpan_eq_of_ne (by simp) (by simp) hwv1]
      exact mem_affineSpan ℝ (by simp)
    have hq : q ∈ line[ℝ, w, v1] := by
      have hc := collinear_insert_of_mem_affineSpan_pair hw2
      rw [hc.affineSpan_eq_of_ne (by simp) (by simp) hwv1]
      exact mem_affineSpan ℝ (by simp)
    have hc := collinear_triple_of_mem_affineSpan_pair hp hq (left_mem_affineSpan_pair ℝ w v1)
    apply hw
    rw [hc.affineSpan_eq_of_ne (by simp) (by simp) hpq]
    exact mem_affineSpan ℝ (by simp)
  · intro h
    exact hw (affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ p q) h hw1)
  · intro h
    exact hw (affineSpan_pair_le_of_mem_of_mem (right_mem_affineSpan_pair ℝ p q) h hw2)
