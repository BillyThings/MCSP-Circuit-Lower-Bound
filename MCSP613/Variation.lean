import MCSP613.Base

/-!
The variation lemma from §3 of Compulsory Variation. All averages use
finite uniform samples. The same supplier may be an arbitrary function
of those samples, with no independence assumption on the supplier.
-/
namespace MCSP613
noncomputable section
open Finset
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

def avg (f : Ω → ℝ) : ℝ := (∑ x, f x) / Fintype.card Ω
theorem avg_const (a : ℝ) : avg (fun _ : Ω => a) = a := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, mul_div_cancel_left₀ _ h]
omit [Nonempty Ω] in
theorem avg_add (f g : Ω → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, sum_add_distrib, add_div]
omit [Nonempty Ω] in
theorem avg_sub (f g : Ω → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg, sum_sub_distrib, sub_div]
omit [Nonempty Ω] in
theorem avg_mul (r : ℝ) (f : Ω → ℝ) :
    avg (fun x => r * f x) = r * avg f := by
  simp [avg, ← mul_sum, mul_div_assoc]
omit [Nonempty Ω] in
theorem avg_sum {ι : Type} (s : Finset ι) (f : ι → Ω → ℝ) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  simp only [avg, div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_comm]
omit [Nonempty Ω] in
theorem avg_mono {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

def signBit (b : Bool) : ℝ := if b then -1 else 1
@[simp] theorem sign_sq (b : Bool) : signBit b ^ 2 = 1 := by cases b <;> norm_num [signBit]
@[simp] theorem sign_xor (a b : Bool) :
    signBit (xor a b) = signBit a * signBit b := by
  cases a <;> cases b <;> norm_num [signBit]

/-- Probability that two independent draws disagree. -/
def variation (h : Ω → Bool) : ℝ :=
  (1 - (avg fun w => signBit (h w)) ^ 2) / 2

omit [Nonempty Ω] in
theorem variation_le (h : Ω → Bool) : variation h ≤ 1/2 := by
  unfold variation; linarith [sq_nonneg (avg fun w => signBit (h w))]

theorem variation_prob (h : Ω → Bool) :
    variation h = avg (fun w => avg (fun v => if h w = h v then (0:ℝ) else 1)) := by
  let H := fun w => signBit (h w)
  have step (w v : Ω) :
      (if h w = h v then (0:ℝ) else 1) = 1/2 - (H w / 2) * H v := by
    dsimp [H]; cases h w <;> cases h v <;> norm_num [signBit]
  simp_rw [step, avg_sub, avg_const, avg_mul]
  have he : (fun w => H w / 2 * avg H) = (fun w => (avg H / 2) * H w) := by
    funext; ring
  rw [he, avg_mul]
  change (1 - (avg H)^2) / 2 = _
  ring

theorem variation_nonneg (h : Ω → Bool) : 0 ≤ variation h := by
  rw [variation_prob]
  have ha : ∀ w, 0 ≤ avg (fun v => if h w = h v then (0:ℝ) else 1) := by
    intro w
    conv_lhs => rw [← avg_const (Ω := Ω) 0]
    exact avg_mono fun v => by split <;> norm_num
  conv_lhs => rw [← avg_const (Ω := Ω) 0]
  exact avg_mono ha

variable {ι : Type} [DecidableEq ι]

/-- A finite Bessel inequality including the constant column. -/
theorem projection (s : Finset ι) (H : Ω → ℝ) (X : ι → Ω → ℝ)
    (unit : ∀ w, H w ^ 2 = 1)
    (centred : ∀ i, avg (X i) = 0)
    (orth : ∀ i j, avg (fun w => X i w * X j w) = if i = j then 1 else 0) :
    (avg H)^2 + ∑ i ∈ s, (avg fun w => X i w * H w)^2 ≤ 1 := by
  let c i := avg fun w => X i w * H w
  let P w := avg H + ∑ i ∈ s, c i * X i w
  have evalP (f : Ω → ℝ) :
      avg (fun w => P w * f w) =
        avg H * avg f + ∑ i ∈ s, c i * avg (fun w => X i w * f w) := by
    simp only [P, add_mul, sum_mul, mul_assoc, avg_add, avg_mul]
    rw [avg_sum s (fun i w => c i * (X i w * f w))]
    simp_rw [avg_mul]
  have pmean : avg P = avg H := by
    simpa [centred, avg_const] using evalP (fun _ => 1)
  have pc (i : ι) (hi : i ∈ s) : avg (fun w => X i w * P w) = c i := by
    simp_rw [show (fun w => X i w * P w) = (fun w => P w * X i w) from
      funext fun _ => mul_comm _ _]
    rw [evalP, centred]
    simp [orth, hi]
  have PP : avg (fun w => P w * P w) = avg H * avg H + ∑ i ∈ s, c i * c i := by
    rw [evalP, pmean]
    congr 1
    exact sum_congr rfl (fun i hi => by rw [pc i hi])
  have PH : avg (fun w => P w * H w) = avg H * avg H + ∑ i ∈ s, c i * c i := evalP H
  have positive := avg_mono (Ω := Ω) (f := fun _ => 0)
    (g := fun w => H w ^ 2 - 2 * (P w * H w) + P w * P w)
    (fun w => by dsimp only; linarith [sq_nonneg (H w - P w)])
  simp only [unit, avg_add, avg_sub, avg_mul, avg_const, PP, PH] at positive
  change (avg H)^2 + ∑ i ∈ s, (c i)^2 ≤ 1
  simp_rw [pow_two]
  linarith

/-- The saving across all incident XORs with distinct raw inputs
is charged once to the variation of their common supplier. -/
theorem supplier_saving (s : Finset ι) (h : Ω → Bool) (x : ι → Ω → Bool)
    (centred : ∀ i, avg (fun w => signBit (x i w)) = 0)
    (orth : ∀ i j, avg (fun w => signBit (x i w) * signBit (x j w)) =
      if i = j then 1 else 0) :
    (∑ i ∈ s, (1/2 - variation (fun w => xor (x i w) (h w)))) ≤ variation h := by
  let H := fun w => signBit (h w)
  let X := fun i w => signBit (x i w)
  have he (i : ι) : 1/2 - variation (fun w => xor (x i w) (h w)) =
      (avg (fun w => X i w * H w))^2 / 2 := by
    simp only [variation, sign_xor, X, H]
    ring
  simp_rw [he]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  change _ ≤ (1 - (avg H)^2) / 2
  linarith [projection s H X (fun w => sign_sq _) centred orth]

end
end MCSP613
