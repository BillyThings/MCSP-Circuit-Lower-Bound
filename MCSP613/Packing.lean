import MCSP613.Affine

/-! §4.2. Greedy packing under the local collision hypothesis, one common
forcing value, averaging over translates of the two-block reserve, and
the resulting bound on the number of direct nonlinear raw consumers. -/
namespace MCSP613
noncomputable section
open Finset
variable {α β : Type} [DecidableEq α] [DecidableEq β]

def Separate (s : Finset α) (a : α → Finset β) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (a i) (a j)

def Peelable (s : Finset α) (a : α → Finset β) : Prop :=
  ∀ u ⊆ s, u.Nonempty → ∃ i ∈ u,
    (u.filter (fun j => j = i ∨ ¬ Disjoint (a i) (a j))).card ≤ 7

theorem pack (s : Finset α) (a : α → Finset β) (h : Peelable s a) :
    ∃ t ⊆ s, Separate t a ∧ s.card ≤ 7 * t.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,hc⟩ := h s (by rfl) hs
      let c := s.filter (fun j => j = i ∨ ¬ Disjoint (a i) (a j))
      have ci : i ∈ c := mem_filter.mpr ⟨hi,Or.inl rfl⟩
      have cs : c ⊆ s := filter_subset _ _
      have rest : s \ c ⊂ s := sdiff_ssubset cs ⟨i,ci⟩
      obtain ⟨t,ht,hsep,hn⟩ := ih (s \ c) rest (fun u hu => h u (hu.trans sdiff_subset))
      have away (j) (hj : j ∈ t) : j ≠ i ∧ Disjoint (a i) (a j) := by
        have h' := mem_sdiff.mp (ht hj)
        have : ¬(j = i ∨ ¬ Disjoint (a i) (a j)) :=
          fun p => h'.2 (mem_filter.mpr ⟨h'.1,p⟩)
        simpa using this
      have ni : i ∉ t := fun x => (away i x).1 rfl
      refine ⟨insert i t, insert_subset hi (ht.trans sdiff_subset), ?_, ?_⟩
      · intro j hj k hk ne
        rcases mem_insert.mp hj with hji | hjt
        · subst j
          exact (away k ((mem_insert.mp hk).resolve_left (Ne.symm ne))).2
        rcases mem_insert.mp hk with hki | hkt
        · subst k
          exact (away j hjt).2.symm
        exact hsep j hjt k hkt ne
      · rw [card_insert_of_not_mem ni]
        have eq := card_sdiff_add_card_eq_card cs
        change c.card ≤ 7 at hc
        omega
    · refine ⟨∅, empty_subset _, ?_, ?_⟩
      · simp [Separate]
      · simp [not_nonempty_iff_eq_empty.mp hs]

omit [DecidableEq α] in
theorem common_bit (s : Finset α) (b : α → Bool) :
    ∃ t ⊆ s, (∃ v, ∀ x ∈ t, b x = v) ∧ s.card ≤ 2 * t.card := by
  have eq := filter_card_add_filter_neg_card_eq_card (s := s) (fun x => b x = true)
  by_cases h : s.card ≤ 2 * (s.filter (fun x => b x = true)).card
  · exact ⟨_, filter_subset _ _, ⟨true, fun _ h' => (mem_filter.mp h').2⟩, h⟩
  · refine ⟨s.filter (fun x => ¬ b x = true), filter_subset _ _,
      ⟨false,fun x hx => ?_⟩,by omega⟩
    simpa using (mem_filter.mp hx).2

def density (Q : ℕ) : ℝ := (1 - (Q:ℝ)⁻¹)^2
def outside {Q : ℕ} (label shift : Fin Q × Fin Q) : Prop :=
  shift.1 ≠ label.1 ∧ shift.2 ≠ label.2

instance decOutside {Q : ℕ} (x y : Fin Q × Fin Q) : Decidable (outside x y) := by
  unfold outside; infer_instance

theorem density_range {Q : ℕ} (h : 2 ≤ Q) : 0 < density Q ∧ density Q ≤ 1 := by
  have hq : (1:ℝ) < Q := by exact_mod_cast (show 1 < Q by omega)
  have hn : 0 < (Q:ℝ)⁻¹ := by positivity
  have hl := inv_lt_one_of_one_lt₀ hq
  unfold density
  constructor
  · exact sq_pos_of_pos (by linarith)
  · nlinarith

theorem density_average {Q : ℕ} (hq : 2 ≤ Q) (x : Fin Q × Fin Q) :
    avg (fun y => if outside x y then (1:ℝ) else 0) = density Q := by
  let r := (univ : Finset (Fin Q)).erase x.1
  let s := (univ : Finset (Fin Q)).erase x.2
  have eq : univ.filter (outside x) = r ×ˢ s := by
    ext y; simp [r,s,outside]
  unfold avg
  rw [← sum_filter, eq, sum_const, card_product, nsmul_eq_mul]
  simp only [r,s,card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    Fintype.card_prod, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]
  have hn : (Q:ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  unfold density
  field_simp
  ring

omit [DecidableEq α] in
theorem reserve {Q : ℕ} (hq : 2 ≤ Q) (s : Finset α) (label : α → Fin Q × Fin Q) :
    ∃ y, density Q * s.card ≤
      (((s.filter (fun i => outside (label i) y)).card : ℕ) : ℝ) := by
  haveI : NeZero Q := ⟨by omega⟩
  let f := fun i y => if outside (label i) y then (1:ℝ) else 0
  have ha : avg (fun y => ∑ i ∈ s, f i y) = density Q * s.card := by
    rw [avg_sum s f]
    simp [f, density_average hq, mul_comm]
  have sumle : (∑ _ : Fin Q × Fin Q, density Q * s.card) ≤
      ∑ y, ∑ i ∈ s, f i y := by
    rw [← ha, sum_const, card_univ, nsmul_eq_mul, avg]
    have hn : (Fintype.card (Fin Q × Fin Q) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [mul_div_cancel₀ _ hn]
  obtain ⟨y,_,hy⟩ := exists_le_of_sum_le univ_nonempty sumle
  refine ⟨y,?_⟩
  dsimp [f] at hy
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hy
  exact hy

/-- The circuit-specific input needed for this step. The surviving size r
must be valid for every separately removable set with one forcing value.
The last inequality expresses the residual first-destination estimate. -/
structure Deletions {n : ℕ} (g Q : ℕ) (direct : Finset (Address n)) where
  eligible : Finset (Address n)
  subset : eligible ⊆ direct
  exceptions : (direct.card : ℝ) ≤ eligible.card + 16 + 2 * (g - 2 * (size n : ℝ) + 4)
  triple : Address n → Finset (Fin g)
  three : ∀ x ∈ eligible, (triple x).card = 3
  local_bound : Peelable eligible triple
  force : Address n → Bool
  label : Address n → Fin Q × Fin Q
  residual : ∀ s ⊆ eligible, Separate s triple → (∃ b, ∀ x ∈ s, force x = b) →
    (∃ y, ∀ x ∈ s, outside (label x) y) →
    ∃ r : ℕ, r + 3 * s.card ≤ g ∧ 2 * size n ≤ r + 4 + 2 * s.card

theorem direct_bound {n g Q : ℕ} {d : Finset (Address n)}
    (hq : 2 ≤ Q) (D : Deletions g Q d) :
    0 ≤ (g:ℝ) - 2 * size n + 4 ∧
    density Q * ((d.card:ℝ) - 16 - 2 * (g - 2 * (size n:ℝ) + 4)) ≤
      14 * (g - 2 * (size n:ℝ) + 4) := by
  obtain ⟨u, hu, hsep, h7⟩ := pack _ _ D.local_bound
  obtain ⟨v,hv,⟨b,hb⟩,h2⟩ := common_bit u D.force
  obtain ⟨y,hy⟩ := reserve hq v D.label
  let s := v.filter (fun i => outside (D.label i) y)
  have sv : s ⊆ v := filter_subset _ _
  have su := sv.trans hv
  obtain ⟨r,hr,hl⟩ := D.residual s (su.trans hu)
    (fun i hi j hj => hsep i (su hi) j (su hj))
    ⟨b,fun i hi => hb i (sv hi)⟩ ⟨y,fun _ hi => (mem_filter.mp hi).2⟩
  have hs : 2 * (size n : ℝ) + s.card ≤ g + 4 := by
    exact_mod_cast (show 2 * size n + s.card ≤ g + 4 by omega)
  have hv14 : (D.eligible.card : ℝ) ≤ 14 * v.card := by
    exact_mod_cast (show D.eligible.card ≤ 14 * v.card by omega)
  have key := mul_le_mul_of_nonneg_left (show
      (d.card : ℝ) - 16 - 2 * (g - 2 * (size n:ℝ) + 4) ≤ 14 * v.card by
        linarith [D.exceptions]) (density_range hq).1.le
  change density Q * v.card ≤ (s.card:ℝ) at hy
  constructor
  · linarith [(Nat.cast_nonneg (α := ℝ) s.card)]
  · linarith

end
end MCSP613
