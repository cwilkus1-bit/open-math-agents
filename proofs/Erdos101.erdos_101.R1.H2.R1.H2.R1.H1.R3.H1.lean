import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3
-- Credit: @cwilkus1-bit
-- A uniformly random 3-colouring puts colours (0, 1, 2) on a triple of distinct points with probability
-- 1/27. Derandomised by the method of conditional expectations: points are coloured one at a time, and
-- a triple weighs 3 for each coordinate already coloured correctly, 0 for one coloured wrongly and 1
-- for one not yet coloured. Colouring a new point multiplies the total weight by 3 when summed over
-- its three colours, so some colour does not decrease it. At the end the weight is 27 per good triple.

/-- Weight of the coordinate `v` that should receive colour `i`, when the points of `V` are coloured by `c`. -/
def oma101_w {α : Type*} [DecidableEq α] (V : Finset α) (c : α → Fin 3) (v : α) (i : Fin 3) : ℕ :=
  if v ∈ V then (if c v = i then 3 else 0) else 1

/-- Total weight of the triples. -/
def oma101_phi {α : Type*} [DecidableEq α] (T : Finset (α × α × α)) (V : Finset α)
    (c : α → Fin 3) : ℕ :=
  ∑ t ∈ T, oma101_w V c t.1 0 * oma101_w V c t.2.1 1 * oma101_w V c t.2.2 2

lemma oma101_w_ne {α : Type*} [DecidableEq α] (V : Finset α) (c : α → Fin 3) {x v : α}
    (hv : v ≠ x) (j i : Fin 3) :
    oma101_w (insert x V) (Function.update c x j) v i = oma101_w V c v i := by
  simp [oma101_w, Finset.mem_insert, hv, Function.update_of_ne hv]

lemma oma101_w_self {α : Type*} [DecidableEq α] (V : Finset α) (c : α → Fin 3) (x : α)
    (j i : Fin 3) :
    oma101_w (insert x V) (Function.update c x j) x i = if j = i then 3 else 0 := by
  simp [oma101_w]

lemma oma101_w_old {α : Type*} [DecidableEq α] (V : Finset α) (c : α → Fin 3) {x : α}
    (hx : x ∉ V) (i : Fin 3) : oma101_w V c x i = 1 := by
  simp [oma101_w, hx]

lemma oma101_term {α : Type*} [DecidableEq α] (V : Finset α) (c : α → Fin 3) {x a b d : α}
    (hx : x ∉ V) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∑ j : Fin 3, oma101_w (insert x V) (Function.update c x j) a 0 *
        oma101_w (insert x V) (Function.update c x j) b 1 *
        oma101_w (insert x V) (Function.update c x j) d 2 =
      3 * (oma101_w V c a 0 * oma101_w V c b 1 * oma101_w V c d 2) := by
  by_cases ha : a = x
  · subst ha
    simp only [oma101_w_self, oma101_w_ne V c hab.symm, oma101_w_ne V c had.symm,
      oma101_w_old V c hx]
    rw [Fin.sum_univ_three]
    simp <;> ring
  · by_cases hb : b = x
    · subst hb
      simp only [oma101_w_self, oma101_w_ne V c ha, oma101_w_ne V c hbd.symm,
        oma101_w_old V c hx]
      rw [Fin.sum_univ_three]
      simp <;> ring
    · by_cases hd : d = x
      · subst hd
        simp only [oma101_w_self, oma101_w_ne V c ha, oma101_w_ne V c hb, oma101_w_old V c hx]
        rw [Fin.sum_univ_three]
        simp <;> ring
      · simp only [oma101_w_ne V c ha, oma101_w_ne V c hb, oma101_w_ne V c hd]
        simp

lemma oma101_pot {α : Type*} [DecidableEq α] (T : Finset (α × α × α))
    (hT : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) (V : Finset α) :
    ∃ c : α → Fin 3, T.card ≤ oma101_phi T V c := by
  induction V using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [oma101_phi, oma101_w]⟩
  | insert x V hx ih =>
    obtain ⟨c, hc⟩ := ih
    have hsum : ∑ j : Fin 3, oma101_phi T (insert x V) (Function.update c x j) =
        3 * oma101_phi T V c := by
      simp only [oma101_phi]
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl
        (fun t ht => oma101_term V c hx (hT t ht).1 (hT t ht).2.1 (hT t ht).2.2)
    rw [Fin.sum_univ_three] at hsum
    by_cases h0 : T.card ≤ oma101_phi T (insert x V) (Function.update c x 0)
    · exact ⟨Function.update c x 0, h0⟩
    · by_cases h1 : T.card ≤ oma101_phi T (insert x V) (Function.update c x 1)
      · exact ⟨Function.update c x 1, h1⟩
      · exact ⟨Function.update c x 2, by omega⟩

lemma oma101_three_col {α : Type*} [DecidableEq α] [Fintype α] (T : Finset (α × α × α))
    (hT : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) :
    ∃ c : α → Fin 3,
      T.card ≤ 27 * (T.filter (fun t => c t.1 = 0 ∧ c t.2.1 = 1 ∧ c t.2.2 = 2)).card := by
  obtain ⟨c, hc⟩ := oma101_pot T hT Finset.univ
  refine ⟨c, hc.trans (le_of_eq ?_)⟩
  simp only [oma101_phi]
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  simp only [oma101_w, Finset.mem_univ, if_true]
  by_cases h0 : c t.1 = 0 <;> by_cases h1 : c t.2.1 = 1 <;> by_cases h2 : c t.2.2 = 2 <;>
    simp [h0, h1, h2]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H1 := by
  classical
  intro S T hT
  obtain ⟨c, hc⟩ := oma101_three_col T hT
  refine ⟨S.filter (fun v => ∃ h : v ∈ S, c ⟨v, h⟩ = 0),
    S.filter (fun v => ∃ h : v ∈ S, c ⟨v, h⟩ = 1),
    S.filter (fun v => ∃ h : v ∈ S, c ⟨v, h⟩ = 2),
    Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, ?_,
    T.filter (fun t => c t.1 = 0 ∧ c t.2.1 = 1 ∧ c t.2.2 = 2), Finset.filter_subset _ _, hc, ?_⟩
  · rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨-, hS, e⟩ := Finset.mem_filter.mp h1
    obtain ⟨-, hS', e'⟩ := Finset.mem_filter.mp h2
    exact absurd (e.symm.trans e') (by decide)
  · rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨-, hS, e⟩ := Finset.mem_filter.mp h1
    obtain ⟨-, hS', e'⟩ := Finset.mem_filter.mp h2
    exact absurd (e.symm.trans e') (by decide)
  · rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨-, hS, e⟩ := Finset.mem_filter.mp h1
    obtain ⟨-, hS', e'⟩ := Finset.mem_filter.mp h2
    exact absurd (e.symm.trans e') (by decide)
  · intro t ht
    obtain ⟨-, h0, h1, h2⟩ := Finset.mem_filter.mp ht
    exact ⟨Finset.mem_filter.mpr ⟨t.1.2, t.1.2, h0⟩, Finset.mem_filter.mpr ⟨t.2.1.2, t.2.1.2, h1⟩,
      Finset.mem_filter.mpr ⟨t.2.2.2, t.2.2.2, h2⟩⟩
