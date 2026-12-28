import Walsh523
import MCSP613.Requests

/-! Charge the two offset values at a single fixed mask. Each disagreement
consumes an error on one of the two samples. The half factor cancels when
we pass from masks to the full sample space. -/
namespace Flip523
noncomputable section
open Finset MCSP613
open scoped Classical

variable {n g : ℕ} {c : Decision n g} {d : Cut c}

def half (h : Sample n → Bool) := Walsh523.sensitivity h / 2

theorem half_le_variation (h : Sample n → Bool) : half h ≤ variation h :=
  (Walsh523.sharp_bound ∅ h).2

theorem half_le (h : Sample n → Bool) : half h ≤ 1/2 :=
  (half_le_variation h).trans (variation_le h)

theorem half_nonneg (h : Sample n → Bool) : 0 ≤ half h := by
  unfold half
  rw [Walsh523.sensitivity_eq]
  positivity

theorem opposite (x a : Address n) : probe (a,false) x ≠ probe (a,true) x := by
  intro eq
  have h := congrArg signBit eq
  rw [probe_sign,probe_sign] at h
  change Walsh523.chi x a * 1 = Walsh523.chi x a * (-1) at h
  have unit : (Walsh523.chi x a)^2 = 1 := by
    have hh := sign_sq (probe (a,false) x)
    rw [probe_sign] at hh
    change (Walsh523.chi x a * 1)^2 = 1 at hh
    rwa [mul_one] at hh
  nlinarith

theorem raw_half (x : Address n) : half (fun s => probe s x) = 1/2 := by
  simp [half,Walsh523.sensitivity,opposite,avg_const]

theorem port_half (c : Decision n g) :
    (∑ i : Port c, half (fun s => values c (probe s) i)) =
      (∑ i ∈ rawXor c, half (signal c i)) + (p c : ℝ)/2 := by
  rw [Fintype.sum_sum_type]
  change (∑ i : ↥(rawXor c), half (signal c i.val)) +
    (∑ i : ↥(direct c), half (fun s => probe s i.val)) = _
  simp only [raw_half,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  rw [show (∑ i : ↥(rawXor c), half (signal c i.val)) =
    ∑ i ∈ rawXor c, half (signal c i) from
    Finset.sum_attach (rawXor c) (fun i => half (signal c i))]
  unfold p
  ring

theorem charge {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → Sample n → Bool)
    (pred : ι → Bool) (bad : Sample n → Finset ι)
    (good : ∀ w, ∀ i ∈ S, i ∉ bad w → f i w = pred i) :
    (∑ i ∈ S, half (f i)) ≤ avg (fun w => ((bad w).card:ℝ)) := by
  let mark := fun (i : ι) (w : Sample n) => if i ∈ bad w then (1:ℝ) else 0
  have per (i) (hi : i ∈ S) : half (f i) ≤ avg (mark i) := by
    unfold half Walsh523.sensitivity
    rw [Walsh523.split (mark i)]
    simp only [avg,div_eq_mul_inv,← sum_mul]
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    apply sum_le_sum
    intro a _
    by_cases he : f i (a,false) = f i (a,true)
    · simp only [if_pos he,mark]
      split <;> split <;> norm_num
    have leak : i ∈ bad (a,false) ∨ i ∈ bad (a,true) := by
      by_contra! h
      exact he ((good _ i hi h.1).trans (good _ i hi h.2).symm)
    rw [if_neg he]
    rcases leak with left|right
    · simp only [mark,if_pos left]
      split <;> norm_num
    · simp only [mark,if_pos right]
      split <;> norm_num
  refine le_trans (sum_le_sum per) ?_
  rw [← avg_sum]
  apply avg_mono
  intro w
  simp only [mark, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2))

theorem bounded_charge {ι : Type} [DecidableEq ι] (S : Finset ι)
    (f : ι → Sample n → Bool) (pred : ι → Bool) (bad : Sample n → Finset ι)
    {b : ℝ} (hb : ∀ w, ((bad w).card:ℝ) ≤ b)
    (good : ∀ w, ∀ i ∈ S, i ∉ bad w → f i w = pred i) :
    (∑ i ∈ S, half (f i)) ≤ b :=
  (charge S f pred bad good).trans
    ((avg_mono (g := fun _ => b) hb).trans_eq (avg_const _))

theorem nonlinear (hc : Decides n c) (R : Requests d) :
    (∑ i ∈ corners c, half (signal c i)) ≤ delta d :=
  bounded_charge (corners c) (signal c) R.good_value R.bad (bad_bound hc R) R.good

theorem formal (hc : Decides n c) (R : Requests d) :
    (∑ i ∈ rawXor c, half (signal c i)) + (p c : ℝ)/2 ≤
      1/2 + 3/2 * d.q + F c + 1/2 * desc n + 3/2 * delta d := by
  obtain ⟨s,_,hs⟩ := exists_max_image univ (fun w => (R.wrong w).card) univ_nonempty
  have bound (w) : ((R.wrong w).card:ℝ) ≤ (R.wrong s).card :=
    Nat.cast_le.mpr (hs w (mem_univ _))
  let f := fun (i : Port c) (w : Sample n) => values c (probe w) i
  have h1 := bounded_charge R.omittedᶜ f R.predict R.wrong bound R.unanimous
  have h2 := sum_le_card_nsmul R.omitted (fun i => half (f i)) (1/2)
    (fun i _ => half_le _)
  rw [nsmul_eq_mul] at h2
  have split := sum_add_sum_compl R.omitted (fun i => half (f i))
  have h3 : R.U + (R.wrong s).card ≤ d.q + desc n + (R.bad s).card := by
    have hq : d.rows.card + d.q = Fintype.card (Port c) := by rw [d.q_eq,port_count]
    have := d.rows_le
    have := R.missing s
    have := reached_count hc d (probe s) _ (R.force s)
    omega
  have h4 : (R.U:ℝ) + (R.wrong s).card ≤ d.q + (desc n:ℝ) + (R.bad s).card := by
    exact_mod_cast h3
  have h5 : (R.C:ℝ) + (R.wrong s).card ≤ 2 * ((R.bad s).card:ℝ) := by
    exact_mod_cast R.pins s
  have h6 : (R.omitted.card:ℝ) ≤ 1 + 2 * (d.q:ℝ) + 2 * F c + R.U + R.C := by
    exact_mod_cast R.omitted_le
  rw [← port_half]
  change (∑ i, half (f i)) ≤ _
  linarith only [split,h1,h2,h4,h5,h6,bad_bound hc R s]

end
end Flip523
#check Flip523.nonlinear
#check Flip523.formal
#print axioms Flip523.nonlinear
#print axioms Flip523.formal
