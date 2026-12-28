import Walsh523
import MCSP613.Signals

/-! An exact decomposition of the slack in the raw parity accounting.
Index groups by the actual physical supplier, including unused suppliers. -/
namespace ByGate523
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

def paid (c : Decision n g) (i : Fin g) := 1/2 - variation (signal c i)
def group (v : Layout c) (k : Address n ⊕ Fin g) :=
  (rawXor c).filter fun i => v.other i = k
def attached (v : Layout c) (j : Fin g) := (group v (.inr j)).image v.raw
def residue (v : Layout c) (j : Fin g) :=
  Walsh523.missing (attached v j) (signal c j) + Walsh523.evenLoss (signal c j)
def loss (v : Layout c) :=
  (∑ j, residue v j) + ∑ j ∈ innerXor c, paid c j

theorem raw_pair (x y : Address n) (ne : x ≠ y) :
    variation (fun s => xor (probe s x) (probe s y)) = 1/2 := by
  have a := Walsh523.affine_saving ({x,y} : Finset _) (fun s => probe s y)
  rw [sum_pair ne] at a
  have zero : variation (fun _ : Sample n => false) = 0 := by
    simp [variation,signBit,avg_const]
  have yy : (fun s => xor (probe s y) (probe s y)) = (fun _ : Sample n => false) :=
    funext (fun _ => Bool.xor_self _)
  rw [yy,zero] at a
  exact le_antisymm (variation_le _) (by linarith only [a,variation_le (fun s => probe s y)])

/-- One group, one exact identity. Raw suppliers cannot save anything. -/
theorem per_group (hc : Ordered c) (v : Layout c) (k : Address n ⊕ Fin g) :
    (∑ i ∈ group v k, paid c i) +
      Sum.elim (fun _ => (0:ℝ)) (residue v) k =
      Sum.elim (fun _ => (0:ℝ)) (fun j => variation (signal c j)) k := by
  cases k with
  | inl y =>
    simp only [Sum.elim_inl,add_zero]
    refine sum_eq_zero ?_
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have ne : v.raw i ≠ y := fun e => v.distinct i hi (by rw [he,e])
    rw [paid,raw_formula hc v i hi,he]
    exact sub_eq_zero.mpr (raw_pair _ _ ne).symm
  | inr j =>
    let f := fun x => 1/2 - variation (fun w => xor (probe w x) (signal c j w))
    have inj : Set.InjOn v.raw ↑(group v (.inr j)) := by
      intro a ha b hb eq
      obtain ⟨ha,ea⟩ := mem_filter.mp ha
      obtain ⟨hb,eb⟩ := mem_filter.mp hb
      exact v.unique _ ha _ hb (ea.trans eb.symm) eq
    have total : (∑ i ∈ group v (.inr j), paid c i) = ∑ x ∈ attached v j, f x := by
      rw [attached,sum_image inj]
      refine sum_congr rfl ?_
      intro i hi
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      rw [paid,raw_formula hc v i hi,e]
      rfl
    rw [total]
    simp only [Sum.elim_inr,residue,← add_assoc]
    exact Walsh523.slack _ _

theorem all_groups (hc : Ordered c) (v : Layout c) :
    (∑ i ∈ rawXor c, paid c i) + ∑ j, residue v j =
      ∑ j, variation (signal c j) := by
  have h := sum_congr (rfl : (univ : Finset (Address n ⊕ Fin g)) = univ)
    (fun k _ => per_group hc v k)
  simp only [sum_add_distrib,group] at h
  rw [sum_fiberwise,Fintype.sum_sum_type,Fintype.sum_sum_type] at h
  simpa using h

theorem exact_loss (hc : Ordered c) (v : Layout c) :
    (M c:ℝ)/2 + loss v = 2 * X c + W c + (F c:ℝ)/2 := by
  have h := all_groups hc v
  have part := sum_sdiff (subset_univ (allXor c)) (f := fun i => variation (signal c i))
  have inner := sum_sdiff (show rawXor c ⊆ allXor c from filter_subset _ _)
    (f := fun i => variation (signal c i))
  rw [← part,← inner] at h
  unfold loss M X W F corners innerXor
  simp only [paid,sum_sub_distrib,sum_const,nsmul_eq_mul] at h ⊢
  linarith only [h]

theorem residue_nonneg (v : Layout c) (j : Fin g) : 0 ≤ residue v j := by
  unfold residue Walsh523.missing Walsh523.evenLoss
  positivity

theorem nonneg (v : Layout c) : 0 ≤ loss v :=
  add_nonneg (sum_nonneg (fun i _ => residue_nonneg v i))
    (sum_nonneg (fun _ _ => sub_nonneg.mpr (variation_le _)))

theorem grouped_saving (hc : Ordered c) (v : Layout c) :
    (M c:ℝ)/2 ≤ X c + (X c + W c + (F c : ℝ)/2) := by
  linarith only [nonneg v,exact_loss hc v]

end
end ByGate523
#check ByGate523.exact_loss
#print axioms ByGate523.grouped_saving
