import Error525

/-! Sharing a supplier can reduce individual error rates. The entire
group pays for the saving once, even if the supplier is nonlinear. -/
namespace Group525
noncomputable section
open MCSP613 Finset Flip523 Error525
open scoped Classical
variable {ι : Type} {n : ℕ}

theorem pair_total (S : Finset ι) (e : ι → ℝ) (hm : 1 < S.card)
    (pairs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1/2 ≤ e i + e j) :
    (S.card:ℝ)/4 ≤ ∑ i ∈ S, e i := by
  have per (i) (hi : i ∈ S) : (S.card:ℝ)/2 - 1/2 + 2*e i ≤
      (S.card:ℝ) * e i + ∑ j ∈ S, e j := by
    have b : ∑ j ∈ S.erase i, (1/2:ℝ) ≤ ∑ j ∈ S.erase i, (e i + e j) :=
      sum_le_sum (fun j hj => pairs i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
    rw [sum_const,nsmul_eq_mul, sum_add_distrib,sum_const,nsmul_eq_mul] at b
    have ce : ((S.erase i).card:ℝ) + 1 = S.card := by exact_mod_cast card_erase_add_one hi
    rw [← ce, ← sum_erase_add _ _ hi]
    linarith only [b]
  have total := sum_le_sum per
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at total
  have pos : 0 < (S.card:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hm)
  apply le_of_mul_le_mul_left _ pos
  linarith only [total]

theorem single (x : Address n) (h : Sample n → Bool) (b : Bool) :
    half (fun w => xor (xor (probe w x) (h w)) b) + half h = 1/2 := by
  let z := fun w => xor (xor (probe w x) (h w)) b
  have he : (fun a : Address n =>
      (if z (a,false) = z (a,true) then (0:ℝ) else 1) +
      (if h (a,false) = h (a,true) then (0:ℝ) else 1)) = fun _ => 1 := by
    funext a
    have op := opposite x a
    unfold z
    cases p : probe (a,false) x <;> cases q : probe (a,true) x <;>
      cases h (a,false) <;> cases h (a,true) <;> cases b <;> simp_all
  change half z + half h = 1/2
  unfold half Walsh523.sensitivity
  rw [← add_div,← avg_add,he,avg_const]

theorem paired (x y : Address n) (ne : x ≠ y) (h : Sample n → Bool)
    (b d : Bool) :
    variation (fun w => xor (xor (xor (probe w x) (h w)) b)
      (xor (xor (probe w y) (h w)) d)) = 1/2 := by
  have cancel : ∀ u v a l r : Bool,
      xor (xor (xor u a) l) (xor (xor v a) r) = xor (xor u v) (xor l r) := by decide
  simp_rw [cancel]
  exact (variation_sign (fun w => xor (probe w x) (probe w y)) (xor b d)).trans
    (Walsh523.pair_variation _ _ ne)

theorem group (S : Finset ι) (x : ι → Address n) (h : Sample n → Bool)
    (z : ι → Sample n → Bool) (p : ι → Bool)
    (inj : Set.InjOn x ↑S)
    (shape : ∀ i ∈ S, ∃ b, z i = fun w => xor (xor (probe w (x i)) (h w)) b) :
    (∑ i ∈ S, (1/2 - 3/2 * rate (z i) (p i))) ≤ half h := by
  rcases lt_trichotomy S.card 1 with he|he|he
  · rw [card_eq_zero.mp (by omega : S.card = 0),sum_empty]
    exact half_nonneg _
  · obtain ⟨i,rfl⟩ := card_eq_one.mp he
    obtain ⟨b,eq⟩ := shape i (mem_singleton_self _)
    rw [sum_singleton,eq]
    have a := half_le_rate (fun w => xor (xor (probe w (x i)) (h w)) b) (p i)
    linarith only [a,single (x i) h b,half_nonneg (fun w => xor (xor (probe w (x i)) (h w)) b)]
  have pairs (i) (hi : i ∈ S) (j) (hj : j ∈ S) (ne : i ≠ j) :
      1/2 ≤ rate (z i) (p i) + rate (z j) (p j) := by
    have v : variation (fun w => xor (z i w) (z j w)) = 1/2 := by
      obtain ⟨a,ha⟩ := shape i hi
      obtain ⟨b,hb⟩ := shape j hj
      rw [ha,hb]
      exact paired _ _ (fun eq => ne (inj hi hj eq)) h _ _
    exact le_trans (balanced (xor (p i) (p j)) v).symm.le (joint _ _ _ _)
  have q := pair_total S (fun i => rate (z i) (p i)) he pairs
  have a := (Walsh523.sharp_bound (S.image x) h).1
  rw [sum_image inj] at a
  have b : (∑ i ∈ S, variation (z i)) ≤ ∑ i ∈ S, (rate (z i) (p i) + 1/8) :=
    sum_le_sum (fun i _ => tangent _ _)
  have cv : (∑ i ∈ S, variation (z i)) =
      ∑ i ∈ S, variation (fun w => xor (probe w (x i)) (h w)) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨d,hd⟩ := shape i hi
    rw [hd]
    exact variation_sign (fun w => xor (probe w (x i)) (h w)) d
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul, ← cv] at a
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at b
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,half]
  linarith only [a,b,q]

end
end Group525
#print axioms Group525.group
