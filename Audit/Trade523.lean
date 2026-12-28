import Offset523
import Layout523
import MCSP613.Predict

/-! Keep ordinary two-sample variation for the output side. Only half
the offset disagreement is required on the supplier side. The same
fixed Requests and Cut are used for both bounds. -/
namespace Trade523
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {d : Cut c}

theorem first (hc : Decides n c) (v : Layout c) (R : Requests d) :
    (size n:ℝ) + 2 * Offset523.rest v ≤
      10 * delta d + 7 * d.q + 5 * desc n + 5 * F c + 2 - p c := by
  have rank : (size n:ℝ) + d.q ≤ (M c:ℝ) + p c + desc n := by
    exact_mod_cast (show size n + d.q ≤ M c + p c + desc n by
      have := rank_count hc d
      have := d.q_eq
      omega)
  have j := formal_variation hc R
  unfold J at j
  linarith only [rank,j,Flip523.formal hc R,Flip523.nonlinear hc R,
    Offset523.offset_ledger hc.1 v]

theorem full (hc : Decides n c) (v : Layout c) (R : Requests d) :
    (size n:ℝ) + 2 * Offset523.rest v + 12 * F c ≤
      27 * ((g:ℝ) - 2 * size n + 4) + 26 * p c + 59 * desc n - 79 := by
  have rank : (size n:ℝ) + d.q ≤ (M c:ℝ) + p c + desc n := by
    exact_mod_cast (show size n + d.q ≤ M c + p c + desc n by
      have := rank_count hc d
      have := d.q_eq
      omega)
  have sparse : (size n:ℝ) ≤ (L c:ℝ) + 1 + desc n := by exact_mod_cast sparse_count hc
  have count : (g:ℝ) = (M c:ℝ) + F c + L c := by exact_mod_cast gate_count c
  have h := first hc v R
  unfold delta at h
  linarith only [h,rank,sparse,count]

theorem tradeoff (hc : Optimal n c) :
    (size n:ℝ) + 12 * F c ≤
      27 * ((g:ℝ) - 2 * size n + 4) + 26 * p c + 59 * desc n - 79 := by
  obtain ⟨v⟩ := Layout523.layout_exists hc
  obtain ⟨d,hs,_⟩ := cut_exists hc.1 v
  obtain ⟨R⟩ := requests_exist hc d hs
  linarith only [full hc.1 v R,Offset523.positive v]

end
end Trade523
#check Trade523.full
#check Trade523.tradeoff
#print axioms Trade523.tradeoff
