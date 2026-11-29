import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R3
-- Credit: @cwilkus1-bit
-- Take the lines occurring in the incidence set I. A line with exactly four points of S occurs in at
-- most four incidences (the point of an incidence is one of those four points), so I has at most
-- four times as many elements as it has lines. The no-five-collinear hypothesis is not needed.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R3.H2 := by
  classical
  intro δ _ S T hTS _ F I hI hprop
  refine ⟨I.image Prod.snd, ?_, ?_⟩
  · have hfib : ∀ L ∈ I.image Prod.snd, (I.filter (fun e => e.2 = L)).card ≤ 4 := by
      intro L hL
      obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp hL
      have hL4 := (hprop e0 he0).2.2.1.2
      have hcard : (S.filter (fun x => x ∈ e0.2)).card = 4 := by
        rw [← hL4, ← Set.ncard_coe_finset]
        congr 1
        ext x
        simp [and_comm]
      rw [← hcard]
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro e he
        have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
        have hp := hprop e he'.1
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hTS hp.1, ?_⟩)
        rw [← he'.2]
        exact hp.2.1
      · intro e he e' he' hfst
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
        have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp he')).2
        exact Prod.ext hfst (h2.trans h2'.symm)
    have hle := Finset.card_le_mul_card_image I 4 hfib
    have hle' : (I.card : ℝ) ≤ 4 * ((I.image Prod.snd).card : ℝ) := by exact_mod_cast hle
    linarith
  · intro L hL
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨hT, hmem, hline, h2⟩ := hprop e he
    exact ⟨hline, h2, e.1, hT, hmem⟩
