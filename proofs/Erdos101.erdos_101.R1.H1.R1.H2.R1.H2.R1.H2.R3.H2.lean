import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H2.R3
-- Credit: @cwilkus1-bit
-- A loopless set W of ordered pairs has a 2-colouring f of the points for which at least half of the
-- pairs get two colours (greedy cut, by induction on the vertex set). Among those, the pairs coloured
-- (true, false) or the pairs coloured (false, true) make up at least a quarter of W, and in either
-- family the first coordinates and the second coordinates have different colours, so they are disjoint.

/-- Greedy cut: some 2-colouring separates the endpoints of at least half of the pairs. -/
lemma oma101_cut_half {α : Type*} [DecidableEq α] (V : Finset α) :
    ∀ W : Finset (α × α), (∀ v ∈ W, v.1 ≠ v.2 ∧ v.1 ∈ V ∧ v.2 ∈ V) →
      ∃ f : α → Bool, W.card ≤ 2 * (W.filter (fun v => f v.1 ≠ f v.2)).card := by
  induction V using Finset.induction_on with
  | empty =>
    intro W hW
    have hWe : W = ∅ :=
      Finset.eq_empty_of_forall_notMem (fun v hv => absurd (hW v hv).2.1 (Finset.notMem_empty _))
    subst hWe
    exact ⟨fun _ => true, by simp⟩
  | insert x V hx ih =>
    intro W hW
    obtain ⟨f, hf⟩ := ih (W.filter (fun v => v.1 ≠ x ∧ v.2 ≠ x)) (by
      intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨hvW, h1, h2⟩ := hv
      obtain ⟨hne, hm1, hm2⟩ := hW v hvW
      exact ⟨hne, (Finset.mem_insert.mp hm1).resolve_left h1,
        (Finset.mem_insert.mp hm2).resolve_left h2⟩)
    -- pairs avoiding `x` are cut by `update f x b` exactly when they are cut by `f`
    have key : ∀ b : Bool,
        (W.filter (fun v => Function.update f x b v.1 ≠ Function.update f x b v.2)).card =
          ((W.filter (fun v => v.1 ≠ x ∧ v.2 ≠ x)).filter (fun v => f v.1 ≠ f v.2)).card +
          ((W.filter (fun v => ¬ (v.1 ≠ x ∧ v.2 ≠ x))).filter
            (fun v => Function.update f x b v.1 ≠ Function.update f x b v.2)).card := by
      intro b
      have h1 : ((W.filter (fun v => Function.update f x b v.1 ≠ Function.update f x b v.2)).filter
            (fun v => v.1 ≠ x ∧ v.2 ≠ x)).card +
          ((W.filter (fun v => Function.update f x b v.1 ≠ Function.update f x b v.2)).filter
            (fun v => ¬ (v.1 ≠ x ∧ v.2 ≠ x))).card =
          (W.filter (fun v => Function.update f x b v.1 ≠ Function.update f x b v.2)).card :=
        Finset.card_filter_add_card_filter_not _
      have e1 : (W.filter (fun v => Function.update f x b v.1 ≠ Function.update f x b v.2)).filter
            (fun v => v.1 ≠ x ∧ v.2 ≠ x) =
          (W.filter (fun v => v.1 ≠ x ∧ v.2 ≠ x)).filter (fun v => f v.1 ≠ f v.2) := by
        ext v
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hvW, hc⟩, h1, h2⟩
          rw [Function.update_of_ne h1, Function.update_of_ne h2] at hc
          exact ⟨⟨hvW, h1, h2⟩, hc⟩
        · rintro ⟨⟨hvW, h1, h2⟩, hc⟩
          refine ⟨⟨hvW, ?_⟩, h1, h2⟩
          rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact hc
      have e2 : (W.filter (fun v => Function.update f x b v.1 ≠ Function.update f x b v.2)).filter
            (fun v => ¬ (v.1 ≠ x ∧ v.2 ≠ x)) =
          (W.filter (fun v => ¬ (v.1 ≠ x ∧ v.2 ≠ x))).filter
            (fun v => Function.update f x b v.1 ≠ Function.update f x b v.2) :=
        Finset.filter_comm _ _ _
      rw [← h1, e1, e2]
    -- a pair through `x` is cut by exactly one of `update f x true`, `update f x false`
    have hx2 : ∀ v ∈ W.filter (fun v => ¬ (v.1 ≠ x ∧ v.2 ≠ x)),
        (¬ (Function.update f x true v.1 ≠ Function.update f x true v.2)) ↔
          (Function.update f x false v.1 ≠ Function.update f x false v.2) := by
      intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨hvW, hvx⟩ := hv
      have hne := (hW v hvW).1
      by_cases h1 : v.1 = x
      · have h2 : v.2 ≠ x := fun h => hne (h1.trans h.symm)
        rw [h1, Function.update_self, Function.update_self, Function.update_of_ne h2,
          Function.update_of_ne h2]
        cases f v.2 <;> simp
      · have h2 : v.2 = x := by
          by_contra h
          exact hvx ⟨h1, h⟩
        rw [h2, Function.update_self, Function.update_self, Function.update_of_ne h1,
          Function.update_of_ne h1]
        cases f v.1 <;> simp
    have hsum : ((W.filter (fun v => ¬ (v.1 ≠ x ∧ v.2 ≠ x))).filter
          (fun v => Function.update f x true v.1 ≠ Function.update f x true v.2)).card +
        ((W.filter (fun v => ¬ (v.1 ≠ x ∧ v.2 ≠ x))).filter
          (fun v => Function.update f x false v.1 ≠ Function.update f x false v.2)).card =
        (W.filter (fun v => ¬ (v.1 ≠ x ∧ v.2 ≠ x))).card := by
      rw [← Finset.filter_congr hx2]
      exact Finset.card_filter_add_card_filter_not _
    have hsplit : (W.filter (fun v => v.1 ≠ x ∧ v.2 ≠ x)).card +
        (W.filter (fun v => ¬ (v.1 ≠ x ∧ v.2 ≠ x))).card = W.card :=
      Finset.card_filter_add_card_filter_not _
    have kT := key true
    have kF := key false
    by_cases hc : W.card ≤
        2 * (W.filter (fun v => Function.update f x true v.1 ≠ Function.update f x true v.2)).card
    · exact ⟨Function.update f x true, hc⟩
    · exact ⟨Function.update f x false, by omega⟩

/-- A loopless set of at least `4 * m` ordered pairs contains `m` pairs whose first coordinates are
disjoint from their second coordinates. -/
lemma oma101_bipartite {α : Type*} [DecidableEq α] (m : ℕ) (W : Finset (α × α))
    (hW : 4 * m ≤ W.card) (hne : ∀ v ∈ W, v.1 ≠ v.2) :
    ∃ W' ⊆ W, W'.card = m ∧ Disjoint (W'.image Prod.fst) (W'.image Prod.snd) := by
  obtain ⟨f, hf⟩ := oma101_cut_half (W.image Prod.fst ∪ W.image Prod.snd) W (fun v hv =>
    ⟨hne v hv, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)⟩)
  have hsub : W.filter (fun v => f v.1 ≠ f v.2) ⊆
      W.filter (fun v => f v.1 = true ∧ f v.2 = false) ∪
        W.filter (fun v => f v.1 = false ∧ f v.2 = true) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    obtain ⟨hvW, hc⟩ := hv
    cases h1 : f v.1 <;> cases h2 : f v.2 <;> simp_all
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hor : m ≤ (W.filter (fun v => f v.1 = true ∧ f v.2 = false)).card ∨
      m ≤ (W.filter (fun v => f v.1 = false ∧ f v.2 = true)).card := by omega
  rcases hor with h | h
  · obtain ⟨W', hW', hcardW'⟩ := Finset.exists_subset_card_eq h
    refine ⟨W', hW'.trans (Finset.filter_subset _ _), hcardW', ?_⟩
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨v, hv, hva⟩ := Finset.mem_image.mp ha
    obtain ⟨v', hv', hv'a⟩ := Finset.mem_image.mp hb
    have e1 : f v.1 = true := (Finset.mem_filter.mp (hW' hv)).2.1
    have e2 : f v'.2 = false := (Finset.mem_filter.mp (hW' hv')).2.2
    rw [hva] at e1
    rw [hv'a, e1] at e2
    exact absurd e2 (by decide)
  · obtain ⟨W', hW', hcardW'⟩ := Finset.exists_subset_card_eq h
    refine ⟨W', hW'.trans (Finset.filter_subset _ _), hcardW', ?_⟩
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨v, hv, hva⟩ := Finset.mem_image.mp ha
    obtain ⟨v', hv', hv'a⟩ := Finset.mem_image.mp hb
    have e1 : f v.1 = false := (Finset.mem_filter.mp (hW' hv)).2.1
    have e2 : f v'.2 = true := (Finset.mem_filter.mp (hW' hv')).2.2
    rw [hva] at e1
    rw [hv'a, e1] at e2
    exact absurd e2 (by decide)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3.H2 := by
  intro m W hW hne
  exact @oma101_bipartite _ _ m W hW hne
