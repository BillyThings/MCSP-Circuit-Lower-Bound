import MCSP613.Lift

/-! §§5.1–5.2. Count requests and control variation from pointwise
pin data. All exceptions are counted on the same circuit and same sample. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical

variable {n g : ℕ} {c : Decision n g} {d : Cut c}

def delta (d : Cut c) : ℝ := 1 + 2 * (d.q : ℝ) + g - M c - size n + desc n

/-- A backward trace at each affine input. The set omitted contains
the sources not subject to a unanimous prediction, including the
fixed exceptions. U counts unused and C counts conflicting sources. -/
structure Requests (d : Cut c) where
  reached : Sample n → Finset (Port c)
  bad : Sample n → Finset (Fin g)
  good_value : Fin g → Bool
  good : ∀ s, ∀ i ∈ corners c, i ∉ bad s → signal c i s = good_value i
  bounded : ∀ s, (reached s).card + (bad s).card ≤
    1 + 2 * d.q + F c + L c
  force : ∀ s, Forces d (probe s) (reached s)
  omitted : Finset (Port c)
  U : ℕ
  C : ℕ
  omitted_le : omitted.card ≤ 1 + 2 * d.q + 2 * F c + U + C
  predict : Port c → Bool
  wrong : Sample n → Finset (Port c)
  unanimous : ∀ s, ∀ i ∈ omittedᶜ, i ∉ wrong s → values c (probe s) i = predict i
  missing : ∀ s, U + (wrong s).card + (reached s).card ≤
    Fintype.card (Port c) + (bad s).card
  pins : ∀ s, C + (wrong s).card ≤ 2 * (bad s).card

variable {Ω ι : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq ι]

/-- Pointwise deviation from a fixed prediction bounds independent
two-sample disagreement. The exceptional sets may depend on the sample. -/
theorem variation_charge (S : Finset ι) (f : ι → Ω → Bool) (pred : ι → Bool)
    (bad : Ω → Finset ι) {b : ℝ} (hb : ∀ w, ((bad w).card:ℝ) ≤ b)
    (good : ∀ w, ∀ i ∈ S, i ∉ bad w → f i w = pred i) :
    (∑ i ∈ S, variation (f i)) ≤ 2 * b := by
  let mark := fun (i : ι) (w : Ω) => if i ∈ bad w then (1:ℝ) else 0
  have per (i) (hi : i ∈ S) : variation (f i) ≤ 2 * avg (mark i) := by
    rw [variation_prob]
    have bound (w v : Ω) :
        (if f i w = f i v then (0:ℝ) else 1) ≤ mark i w + mark i v := by
      by_cases hw : i ∈ bad w <;> by_cases hv : i ∈ bad v
      · simp [mark,hw,hv]; split <;> norm_num
      · simp [mark,hw,hv]; split <;> norm_num
      · simp [mark,hw,hv]; split <;> norm_num
      · simp [mark,hw,hv,good w i hi hw,good v i hi hv]
    refine le_trans (avg_mono (fun w => avg_mono (bound w))) ?_
    simp_rw [avg_add, avg_const]
    linarith
  have col (w : Ω) : ∑ i ∈ S, mark i w ≤ b := by
    simp only [mark, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact le_trans (Nat.cast_le.mpr (card_le_card (show
      S.filter (fun i => i ∈ bad w) ⊆ bad w from fun _ hi => (mem_filter.mp hi).2))) (hb w)
  refine le_trans (sum_le_sum per) ?_
  rw [← mul_sum, ← avg_sum]
  exact mul_le_mul_of_nonneg_left ((avg_mono (g := fun _ => b) col).trans_eq
    (avg_const b)) (by norm_num)

theorem bad_bound (hc : Decides n c) (R : Requests d) (s : Sample n) :
    ((R.bad s).card : ℝ) ≤ delta d := by
  have h : (R.bad s).card + M c + size n ≤ 1 + 2*d.q + g + desc n := by
    have := R.bounded s
    have := reached_count hc d (probe s) _ (R.force s)
    have := gate_count c
    omega
  have h' : ((R.bad s).card : ℝ) + M c + size n ≤ 1 + 2*(d.q:ℝ) + g + desc n := by
    exact_mod_cast h
  unfold delta; linarith

theorem nonlinear_variation (hc : Decides n c) (R : Requests d) :
    W c ≤ 2 * delta d :=
  variation_charge (corners c) (signal c) R.good_value R.bad (bad_bound hc R) R.good

theorem formal_variation (hc : Decides n c) (R : Requests d) :
    J c ≤ 1/2 + 5/2 * d.q + F c + 3/2 * desc n + 5/2 * delta d := by
  obtain ⟨s,_,hs⟩ := exists_max_image univ (fun w => (R.wrong w).card) univ_nonempty
  have bound (w) : ((R.wrong w).card:ℝ) ≤ (R.wrong s).card :=
    Nat.cast_le.mpr (hs w (mem_univ _))
  let f := fun (i : Port c) (w : Sample n) => values c (probe w) i
  have h1 := variation_charge R.omittedᶜ f R.predict R.wrong bound R.unanimous
  have h2 := sum_le_card_nsmul R.omitted (fun i => variation (f i)) (1/2)
    (fun i _ => variation_le _)
  rw [nsmul_eq_mul] at h2
  have split := sum_add_sum_compl R.omitted (fun i => variation (f i))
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
  rw [← port_variation]
  change (∑ i, variation (f i)) ≤ _
  linarith only [split,h1,h2,h4,h5,h6,bad_bound hc R s,Nat.cast_nonneg (α := ℝ) R.U]

/-- The two uses of q are separate. The bound on q+F also needs the
sparse-count lemma, whereas the bound on delta only needs the row count. -/
theorem total_variation_bound (hc : Decides n c) (v : Layout c) (R : Requests d) :
    (size n : ℝ) ≤ 37 * ((g:ℝ) - 2 * size n + 4) + 36 * p c + 81 * desc n - 109 := by
  have rank : (size n:ℝ) ≤ (M c:ℝ) + p c - d.q + desc n := by
    have aux : size n + d.q ≤ M c + p c + desc n := by
      have := rank_count hc d
      have := d.q_eq
      omega
    have aux' : (size n:ℝ) + d.q ≤ (M c:ℝ) + p c + desc n := by exact_mod_cast aux
    linarith
  have sparse : (size n:ℝ) ≤ (L c:ℝ) + 1 + desc n := by exact_mod_cast sparse_count hc
  have sum : (g:ℝ) = (M c:ℝ) + F c + L c := by exact_mod_cast gate_count c
  have j := formal_variation hc R
  unfold J at j
  have a : (size n:ℝ) ≤ 14 * delta d + 9 * d.q + 7 * desc n + 5 * F c + 2 - p c := by
    linarith only [rank,j,nonlinear_variation hc R,grouped_saving hc.1 v]
  unfold delta at a
  linarith only [a,rank,sparse,sum,Nat.cast_nonneg (α := ℝ) (F c)]

end
end MCSP613
