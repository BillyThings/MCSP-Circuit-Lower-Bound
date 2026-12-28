import Lift524
import Repair524
import Clash524
import Offset523

/-! Combine the cover bound on conflicting sources with a direct count
of realised tables and the offset-sensitive parity identity. -/
namespace Trade524
noncomputable section
open MCSP613 Finset Flip523
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {d : Cut c}

def surplus (c : Decision n g) : ℝ := (L c:ℝ) + 1 + desc n - size n

theorem nonneg (hc : Decides n c) : 0 ≤ surplus c := by
  have h : (size n:ℝ) ≤ (L c:ℝ) + 1 + desc n := by
    exact_mod_cast Sparse524.sparse_count hc
  exact sub_nonneg.mpr h

theorem identity (d : Cut c) : delta d = surplus c + 2 * d.q + F c := by
  have count : (g:ℝ) = (M c:ℝ) + F c + L c := by exact_mod_cast gate_count c
  unfold delta surplus
  linarith only [count]

theorem bad (hc : Decides n c) (R : Requests d) (z : Sample n) :
    ((R.bad z).card:ℝ) ≤ delta d := by
  have h : (R.bad z).card + M c + size n ≤ 1 + 2*d.q + g + desc n := by
    have := R.bounded z
    have := Lift524.reached_count d _ _ hc (R.force z)
    have := gate_count c
    omega
  have e : ((R.bad z).card:ℝ) + M c + size n ≤ 1 + 2*(d.q:ℝ) + g + desc n := by
    exact_mod_cast h
  unfold delta
  linarith only [e]

theorem wrong (hc : Decides n c) (R : Requests d) (z : Sample n) :
    ((R.wrong z).card:ℝ) ≤ d.q + (desc n:ℝ) + delta d - R.U := by
  have h : R.U + (R.wrong z).card ≤ d.q + desc n + (R.bad z).card := by
    have hq : d.rows.card + d.q = Fintype.card (Port c) := by rw [d.q_eq,port_count]
    have := d.rows_le
    have := R.missing z
    have := Lift524.reached_count d _ _ hc (R.force z)
    omega
  have e : (R.U:ℝ) + (R.wrong z).card ≤ d.q + (desc n:ℝ) + (R.bad z).card := by
    exact_mod_cast h
  linarith only [e,bad hc R z]

theorem charge (hc : Decides n c) (R : Requests d) :
    X c + (∑ i ∈ rawXor c, half (signal c i)) +
      (∑ i ∈ corners c, half (signal c i)) + p c + 2*(R.U:ℝ) ≤
      1 + 5*(d.q:ℝ) + 2*F c + 3*desc n + 4*delta d + R.C := by
  let f := fun (i : Port c) (z : Sample n) => values c (probe z) i
  have v := variation_charge R.omittedᶜ f R.predict R.wrong (wrong hc R) R.unanimous
  have a := bounded_charge R.omittedᶜ f R.predict R.wrong (wrong hc R) R.unanimous
  have vm := sum_le_card_nsmul R.omitted (fun i => variation (f i)) (1/2)
    (fun i _ => variation_le _)
  have am := sum_le_card_nsmul R.omitted (fun i => half (f i)) (1/2)
    (fun i _ => half_le _)
  rw [nsmul_eq_mul] at vm am
  have vtot := sum_add_sum_compl R.omitted (fun i => variation (f i))
  have atot := sum_add_sum_compl R.omitted (fun i => half (f i))
  have om : (R.omitted.card:ℝ) ≤ 1 + 2 * (d.q:ℝ) + 2 * F c + R.U + R.C := by
    exact_mod_cast R.omitted_le
  have corners_le := bounded_charge (corners c) (signal c) R.good_value R.bad (bad hc R) R.good
  have vv : (∑ i, variation (f i)) = X c + (p c:ℝ)/2 := port_variation c
  have aa : (∑ i, half (f i)) = (∑ i ∈ rawXor c, half (signal c i)) + (p c:ℝ)/2 := port_half c
  linarith only [v,a,vm,am,vtot,atot,om,corners_le,vv,aa]

theorem rank (hc : Decides n c) (d : Cut c) :
    (size n:ℝ) + d.q ≤ (M c:ℝ) + p c + desc n := by
  exact_mod_cast (show size n + d.q ≤ M c + p c + desc n by
    have := Lift524.rank_count d hc
    have := d.q_eq
    omega)

theorem full (hc : Decides n c) (v : Layout c) (R : Requests d)
    (cl : R.C + 3 * size n ≤ 3 * (L c + 1 + desc n)) :
    (size n:ℝ) + 2 * Offset523.rest v + 12 * F c + 11 * surplus c + 4 * R.U ≤
      25 * ((g:ℝ) - 2 * size n + 4) + 24 * p c + 57 * desc n - 73 := by
  have bound : (R.C:ℝ) ≤ 3 * surplus c := by
    have hh : (R.C:ℝ) + 3 * size n ≤ 3 * ((L c:ℝ) + 1 + desc n) := by exact_mod_cast cl
    unfold surplus
    linarith only [hh]
  have eq : (g:ℝ) = (M c:ℝ) + F c + L c := by exact_mod_cast gate_count c
  have h : (d.q:ℝ) + F c + surplus c ≤
      (g:ℝ) - 2 * size n + 4 + p c + 2 * desc n - 3 := by
    unfold surplus
    linarith only [rank hc d,eq]
  linarith only [rank hc d,charge hc R,Offset523.offset_ledger hc.1 v,identity d,h,bound]

theorem tradeoff (hc : Optimal n c) :
    (size n:ℝ) + 12 * F c + 11 * surplus c ≤
      25 * ((g:ℝ) - 2 * size n + 4) + 24 * p c + 57 * desc n - 73 := by
  obtain ⟨v⟩ := Layout523.layout_exists hc
  obtain ⟨d,hs,_⟩ := Repair524.cut_exists hc.1 v
  obtain ⟨R,cl⟩ := Clash524.requests hc d hs
  linarith only [full hc.1 v R cl,Offset523.positive v,Nat.cast_nonneg (α := ℝ) R.U]

end
end Trade524
#check Trade524.charge
#check Trade524.full
#check Trade524.tradeoff
#print axioms Trade524.tradeoff
