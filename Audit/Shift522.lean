import Color522

/-! Exact, integer double counting with an arbitrary natural weight per input.
A choice of color, bit and reserve shift works simultaneously. -/
namespace Shift522
open MCSP613 Finset
variable {α β : Type} {Q : ℕ}

/-- Every input reaches exactly L choices, without independence assumptions. -/
theorem double {γ : Type} [Fintype γ] [Nonempty γ]
    (s : Finset α) (w : α → ℕ) (p : α → γ → Prop) [DecidableRel p]
    (L : ℕ) (hits : ∀ x ∈ s, (univ.filter (p x)).card = L) :
    ∃ y, L * (∑ x ∈ s, w x) ≤ Fintype.card γ * ∑ x ∈ s.filter (fun x => p x y), w x := by
  let f (x : α) (y : γ) := if p x y then w x else 0
  have row (x) (hx : x ∈ s) : ∑ y, f x y = L * w x := by
    simp only [f,← sum_filter,sum_const,hits x hx,smul_eq_mul]
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun y => ∑ x ∈ s, f x y) univ_nonempty
  refine ⟨y,?_⟩
  calc
    _ = ∑ x ∈ s, ∑ y, f x y := by rw [mul_sum]; exact sum_congr rfl fun x hx => (row x hx).symm
    _ = ∑ y, ∑ x ∈ s, f x y := sum_comm
    _ ≤ ∑ _ : γ, ∑ x ∈ s, f x y := sum_le_sum hy
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul,sum_filter]

theorem common_bit (s : Finset α) (b : α → Bool) :
    ∃ t ⊆ s, (∃ v, ∀ x ∈ t, b x = v) ∧ s.card ≤ 2 * t.card := by
  obtain ⟨v,hv⟩ := Color522.largest s b
  exact ⟨_,filter_subset (fun x => b x = v) s,⟨v,fun _ hx => (mem_filter.mp hx).2⟩,
    by simpa using hv⟩

theorem hits (v : Fin Q × Fin Q) :
    (univ.filter (outside v)).card = (Q - 1)^2 := by
  have shape : univ.filter (outside v) = (univ.erase v.1) ×ˢ (univ.erase v.2) := by
    ext y
    simp [outside]
  rw [shape, card_product,card_erase_of_mem (mem_univ _),card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin,sq]

theorem density_mul (hq : 0 < Q) :
    density Q * (Q:ℝ)^2 = (((Q - 1)^2 : ℕ):ℝ) := by
  have pos : 0 < (Q:ℝ) := by exact_mod_cast hq
  unfold density
  rw [Nat.cast_pow,Nat.cast_sub hq,Nat.cast_one,← mul_pow, sub_mul,one_mul,
    inv_mul_cancel₀ pos.ne']

theorem fraction (hq : 0 < Q) {m a b : ℕ}
    (h : (Q - 1)^2 * a ≤ m * Q^2 * b) : density Q * a ≤ (m:ℝ) * b := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (Q:ℝ)^2)
  rw [mul_right_comm, density_mul hq, mul_right_comm (m:ℝ)]
  exact_mod_cast h

theorem reserve (hq : 2 ≤ Q) (s : Finset α) (label : α → Fin Q × Fin Q) :
    ∃ y, density Q * s.card ≤ (((s.filter (fun i => outside (label i) y)).card : ℕ) : ℝ) := by
  haveI : NeZero Q := ⟨by omega⟩
  obtain ⟨y,hy⟩ := double s (fun _ => 1) (fun x y => outside (label x) y) ((Q-1)^2)
    (fun x _ => hits _)
  have h : (Q - 1)^2 * s.card ≤ 1 * Q^2 * (s.filter (fun i => outside (label i) y)).card := by
    simpa [Fintype.card_prod,sq] using hy
  exact ⟨y,by simpa using fraction (by omega : 0 < Q) h⟩

/-- Uniform multiplicity over joint choices even for adversarial, repeated labels. -/
theorem joint_hits {γ : Type} [Fintype γ] [DecidableEq γ] (a : γ) (v : Fin Q × Fin Q) :
    (univ.filter (fun y : γ × (Fin Q × Fin Q) => a = y.1 ∧ outside v y.2)).card =
      (Q - 1)^2 := by
  have eq : univ.filter (fun y : γ × (Fin Q × Fin Q) => a = y.1 ∧ outside v y.2) =
      ({a} : Finset γ) ×ˢ univ.filter (outside v) := by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_product,mem_singleton,eq_comm]
  rw [eq,card_product,card_singleton,one_mul,hits]

variable [DecidableEq α] [DecidableEq β]
theorem weighted {m : ℕ} (hm : 0 < m) (hq : 0 < Q)
    (s : Finset α) (a : α → Finset β)
    (h : ∀ u ⊆ s, u.Nonempty → ∃ i ∈ u,
      (u.filter (fun j => j = i ∨ ¬ Disjoint (a i) (a j))).card ≤ m)
    (b : α → Bool) (label : α → Fin Q × Fin Q) (w : α → ℕ) :
    ∃ t ⊆ s, Separate t a ∧ (∃ v, ∀ x ∈ t, b x = v) ∧
      (∃ y, ∀ x ∈ t, outside (label x) y) ∧
      (Q-1)^2 * (∑ x ∈ s, w x) ≤ (2*m) * Q^2 * ∑ x ∈ t, w x := by
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero Q := ⟨hq.ne'⟩
  obtain ⟨f,hf⟩ := Color522.colorN s a m hm h
  let key := fun x => (f x,b x)
  let p := fun (x : α) (z : (Fin m × Bool) × (Fin Q × Fin Q)) =>
    key x = z.1 ∧ outside (label x) z.2
  obtain ⟨z,hz⟩ := double s w p ((Q-1)^2) (fun x _ => joint_hits _ _)
  refine ⟨s.filter (fun x => p x z),filter_subset _ _,?_,⟨z.1.2,?_⟩,⟨z.2,?_⟩,?_⟩
  · intro x hx y hy ne
    obtain ⟨xs,xe,_⟩ := mem_filter.mp hx
    obtain ⟨ys,ye,_⟩ := mem_filter.mp hy
    exact hf x xs y ys ne (congrArg Prod.fst (xe.trans ye.symm))
  · intro x hx
    exact congrArg Prod.snd ((mem_filter.mp hx).2.1)
  · exact fun _ hx => (mem_filter.mp hx).2.2
  · simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Nat.mul_comm m 2,sq] using hz

end Shift522
#check Shift522.weighted
#print axioms Shift522.weighted
#print axioms Shift522.reserve
