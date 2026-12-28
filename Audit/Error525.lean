import Flip523

/-! A pointwise budget with an arbitrary moving error set. -/
namespace Error525
noncomputable section
open MCSP613 Finset Flip523
open scoped Classical
variable {Ω ι : Type} [Fintype Ω] [Nonempty Ω]

def rate (f : Ω → Bool) (p : Bool) : ℝ := avg (fun w => if f w = p then (0:ℝ) else 1)

omit [Nonempty Ω] in
theorem positive (f : Ω → Bool) (p : Bool) : 0 ≤ rate f p := by
  unfold rate avg
  exact div_nonneg (sum_nonneg (fun _ _ => by split <;> norm_num)) (by positivity)

theorem formula (f : Ω → Bool) (p : Bool) :
    variation f = 2 * rate f p * (1 - rate f p) := by
  have he : (fun w => signBit p * signBit (f w)) =
      (fun w => 1 - 2 * (if f w = p then (0:ℝ) else 1)) := by
    funext w
    cases p <;> cases f w <;> norm_num [signBit]
  have h := congrArg avg he
  rw [avg_mul,avg_sub,avg_const,avg_mul] at h
  have eq := congrArg (fun x : ℝ => x^2) h
  dsimp only at eq
  rw [mul_pow,sign_sq,one_mul] at eq
  unfold variation rate
  rw [eq]
  ring

theorem balanced {f : Ω → Bool} (p : Bool) (v : variation f = 1/2) :
    rate f p = 1/2 := by
  rw [formula f p] at v
  nlinarith [sq_nonneg (rate f p - 1/2)]

theorem tangent (f : Ω → Bool) (p : Bool) :
    variation f ≤ rate f p + 1/8 := by
  rw [formula f p]
  nlinarith [sq_nonneg (rate f p - 1/4)]

omit [Nonempty Ω] in
theorem joint (f g : Ω → Bool) (p q : Bool) :
    rate (fun w => xor (f w) (g w)) (xor p q) ≤ rate f p + rate g q := by
  unfold rate
  rw [← avg_add]
  apply avg_mono
  intro w
  dsimp only
  cases f w <;> cases g w <;> cases p <;> cases q <;> norm_num

theorem errors_le (S : Finset ι) (f : ι → Ω → Bool) (pred : ι → Bool)
    (bad : Ω → Finset ι) {b : ℝ} (hb : ∀ w, ((bad w).card:ℝ) ≤ b)
    (good : ∀ w, ∀ i ∈ S, i ∉ bad w → f i w = pred i) :
    (∑ i ∈ S, rate (f i) (pred i)) ≤ b := by
  unfold rate
  rw [← avg_sum S (fun i w => if f i w = pred i then (0:ℝ) else 1)]
  refine le_trans (b := avg (fun _ : Ω => b)) (avg_mono ?_) (avg_const _).le
  intro w
  have neg (i) : (if f i w = pred i then (0:ℝ) else 1) =
      (if f i w ≠ pred i then (1:ℝ) else 0) := by simp
  simp only [neg, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hb w)
  intro i h
  by_contra he
  exact (mem_filter.mp h).2 (good w i (mem_filter.mp h).1 he)

theorem exact_variation (S : Finset ι) (f : ι → Ω → Bool) (p : ι → Bool) :
    (∑ i ∈ S, variation (f i)) + 2 * ∑ i ∈ S, (rate (f i) (p i))^2 =
      2 * ∑ i ∈ S, rate (f i) (p i) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [formula _ (p i)]
  ring

theorem variation_charge (S : Finset ι) (f : ι → Ω → Bool) (pred : ι → Bool)
    (bad : Ω → Finset ι) {b : ℝ} (hb : ∀ w, ((bad w).card:ℝ) ≤ b)
    (good : ∀ w, ∀ i ∈ S, i ∉ bad w → f i w = pred i) :
    (∑ i ∈ S, variation (f i)) ≤ 2 * b := by
  have non : 0 ≤ ∑ i ∈ S, (rate (f i) (pred i))^2 := by positivity
  linarith only [exact_variation S f pred, errors_le S f pred bad hb good, non]

theorem half_le_rate {n : ℕ} (f : Sample n → Bool) (p : Bool) : half f ≤ rate f p := by
  unfold rate half Walsh523.sensitivity
  rw [Walsh523.split,div_eq_inv_mul, ← avg_mul]
  apply avg_mono
  intro a
  cases p <;> cases f (a,false) <;> cases f (a,true) <;> norm_num

end
end Error525
#print axioms Error525.variation_charge
