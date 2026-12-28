import ByGate523
import Flip523

/-! Separate variation detectable by complementing a probe from
variation only visible across masks. -/
namespace Offset523
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}
open ByGate523 Flip523

def rest (v : Layout c) :=
  (∑ j, Walsh523.missing (attached v j) (signal c j)) +
    ∑ j ∈ innerXor c, (1/2 - half (signal c j))

theorem positive (v : Layout c) : 0 ≤ rest v := by
  apply add_nonneg _ (sum_nonneg fun j _ => sub_nonneg.mpr (half_le _))
  exact sum_nonneg fun j _ => by unfold Walsh523.missing; positivity

theorem offset_ledger (hc : Ordered c) (v : Layout c) :
    (M c:ℝ)/2 + rest v = X c + (∑ i ∈ rawXor c, half (signal c i)) +
      (∑ i ∈ corners c, half (signal c i)) + (F c:ℝ)/2 := by
  have bal := all_groups hc v
  have exactV (j : Fin g) :
      variation (signal c j) = half (signal c j) + Walsh523.evenLoss (signal c j) :=
    (Walsh523.variation_split _).symm
  conv_rhs at bal => arg 2; ext j; rw [exactV]
  simp only [residue,sum_add_distrib] at bal
  have part := sum_sdiff (subset_univ (allXor c)) (f := fun j => half (signal c j))
  have inner := sum_sdiff (show rawXor c ⊆ allXor c from filter_subset _ _) (f := fun j => half (signal c j))
  rw [← part,← inner] at bal
  unfold rest M X corners F innerXor
  simp only [paid, sum_sub_distrib,sum_const,nsmul_eq_mul] at bal ⊢
  linarith only [bal]

/-- An XOR or XNOR of two raw addresses has zero offset capacity. -/
def pairSlots (v : Layout c) := (rawXor c).filter fun i => ∃ y, v.other i = .inl y

theorem pair_loss (hc : Ordered c) (v : Layout c) (i) (hi : i ∈ pairSlots v) :
    Walsh523.evenLoss (signal c i) = 1/2 := by
  obtain ⟨hr,y,eq⟩ := mem_filter.mp hi
  have ne : v.raw i ≠ y := fun e => v.distinct i hr (by rw [eq,e])
  have hv : variation (signal c i) = 1/2 := by
    rw [raw_formula hc v i hr,eq]
    exact raw_pair _ _ ne
  have even (a : Address n) : signal c i (a,false) = signal c i (a,true) := by
    obtain ⟨b,hb⟩ := (mem_filter.mp ((mem_filter.mp hr).1 : i ∈ allXor c)).2
    have changeBit (x : Address n) : probe (a,true) x = !(probe (a,false) x) :=
      Bool.eq_not_of_ne (opposite x a).symm
    have pin (z : Bool) : signal c i (a,z) =
        xor (xor (probe (a,z) (v.raw i)) (probe (a,z) y)) b := by
      unfold signal
      rw [gate_eval hc,hb]
      have h := v.pins i hr
      rw [eq] at h
      rcases h with h|h
      · rw [show (c.1 i).1 = .inl (v.raw i) from congrArg Prod.fst h,
            show (c.1 i).2.1 = .inl y from congrArg Prod.snd h]; rfl
      · rw [show (c.1 i).2.1 = .inl (v.raw i) from congrArg Prod.fst h,
            show (c.1 i).1 = .inl y from congrArg Prod.snd h]
        exact congrArg (fun t => xor t b) (Bool.xor_comm _ _)
    rw [pin,pin,changeBit,changeBit]
    cases probe (a,false) (v.raw i) <;> cases probe (a,false) y <;> rfl
  have non : Walsh523.sensitivity (signal c i) = 0 := by
    simp [Walsh523.sensitivity,even,avg_const]
  have h := Walsh523.variation_split (signal c i)
  rw [non,hv] at h
  linarith only [h]

theorem strengthened (hc : Ordered c) (v : Layout c) :
    (M c:ℝ)/2 + (pairSlots v).card/2 ≤ 2 * X c + W c + (F c:ℝ)/2 := by
  have le := sum_le_sum_of_subset_of_nonneg (subset_univ (pairSlots v))
    (f := residue v) (fun j _ _ => residue_nonneg v j)
  have s : (∑ _i ∈ pairSlots v, (1:ℝ)/2) ≤ ∑ i ∈ pairSlots v, residue v i := by
    apply sum_le_sum
    intro i hi
    rw [residue,pair_loss hc v i hi]
    exact le_add_of_nonneg_left (by unfold Walsh523.missing; positivity)
  rw [sum_const,nsmul_eq_mul] at s
  have e := exact_loss hc v
  have pos : 0 ≤ ∑ j ∈ innerXor c, paid c j :=
    sum_nonneg fun _ _ => sub_nonneg.mpr (variation_le _)
  unfold loss at e
  linarith only [e,s,le,pos]

end
end Offset523
#check Offset523.offset_ledger
#check Offset523.strengthened
#print axioms Offset523.offset_ledger
