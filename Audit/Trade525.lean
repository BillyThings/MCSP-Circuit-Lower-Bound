import Trade524
import Price525
import Requests525

/-! Same cut and fixed predictions for the entire family of probes.
Each reached or erroneous set is allowed to vary with the probe. -/
namespace Trade525
noncomputable section
open MCSP613 Finset Flip523 Trade524
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {d : Cut c}

theorem charge (hc : Decides n c) (v : Layout c) (R : Requests d) :
    (M c:ℝ)/2 + p c ≤
    (R.omitted.card:ℝ) + 5/2 * ((d.q:ℝ) + desc n + delta d - R.U) + delta d + (F c:ℝ)/2 := by
  let f := fun (i : Port c) (s : Sample n) => values c (probe s) i
  let tag := fun i => if i ∈ R.omitted then none else some (R.predict i)
  let cost := fun i => Price525.price (f i) (tag i)
  have eo := Error525.errors_le R.omittedᶜ f R.predict R.wrong (Trade524.wrong hc R) R.unanimous
  have fixed : (∑ i ∈ R.omitted, cost i) = (R.omitted.card:ℝ) * (1/2) := by
    calc
      _ = ∑ _i ∈ R.omitted, (1/2:ℝ) := by
        apply sum_congr rfl
        intro i hi
        simp only [cost,tag,if_pos hi,Price525.price]
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have free : (∑ i ∈ R.omittedᶜ, cost i) =
      3/2 * ∑ i ∈ R.omittedᶜ, Error525.rate (f i) (R.predict i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    simp only [cost,tag,if_neg (mem_compl.mp hi),Price525.price]
  have total := sum_add_sum_compl R.omitted cost
  rw [fixed,free] at total
  have am := sum_le_card_nsmul R.omitted (fun i => half (f i)) (1/2)
    (fun i _ => half_le _)
  rw [nsmul_eq_mul] at am
  have atot := sum_add_sum_compl R.omitted (fun i => half (f i))
  have a := bounded_charge R.omittedᶜ f R.predict R.wrong (Trade524.wrong hc R) R.unanimous
  have corners_le := bounded_charge (corners c) (signal c) R.good_value R.bad (bad hc R) R.good
  have aa : (∑ i, half (f i)) = (∑ i ∈ rawXor c, half (signal c i)) + (p c:ℝ)/2 := port_half c
  have pr : (M c:ℝ)/2 + (p c:ℝ)/2 ≤ (∑ i, cost i) + (∑ i ∈ rawXor c, half (signal c i)) +
      (∑ i ∈ corners c, half (signal c i)) + (F c:ℝ)/2 := Price525.ports hc.1 v tag
  linarith only [pr,eo,total,am,atot,a,corners_le,aa]

theorem full (hc : Decides n c) (v : Layout c) (R : Requests d)
    (cl : R.C + 3 * size n ≤ 3 * (L c + 1 + desc n)) :
    (size n:ℝ) + 10 * F c + 9 * surplus c + 3 * R.U ≤
      22 * ((g:ℝ) - 2 * size n + 4) + 21 * p c + 50 * desc n - 64 := by
  have bound : (R.C:ℝ) ≤ 3 * surplus c := by
    have hh : (R.C:ℝ) + 3 * size n ≤ 3 * ((L c:ℝ) + 1 + desc n) := by exact_mod_cast cl
    unfold surplus
    linarith only [hh]
  have eq : (g:ℝ) = (M c:ℝ) + F c + L c := by exact_mod_cast gate_count c
  have h : (d.q:ℝ) + F c + surplus c ≤
      (g:ℝ) - 2 * size n + 4 + p c + 2 * desc n - 3 := by
    unfold surplus
    linarith only [Trade524.rank hc d,eq]
  have om : (R.omitted.card:ℝ) ≤ 1 + 2 * (d.q:ℝ) + 2 * F c + R.U + R.C := by
    exact_mod_cast R.omitted_le
  linarith only [Trade524.rank hc d,charge hc v R,identity d,h,bound,om]

theorem tradeoff (hc : Optimal n c) :
    (size n:ℝ) + 10 * F c + 9 * Trade524.surplus c ≤
      22 * ((g:ℝ) - 2 * size n + 4) + 21 * p c + 50 * desc n - 64 := by
  obtain ⟨v⟩ := Layout523.layout_exists hc
  obtain ⟨d,hs,_⟩ := Repair524.cut_exists hc.1 v
  obtain ⟨R,cl⟩ := Requests525.requests hc d hs
  linarith only [full hc.1 v R cl,Nat.cast_nonneg (α := ℝ) R.U]

end
end Trade525
#check Trade525.full
#print axioms Trade525.tradeoff
