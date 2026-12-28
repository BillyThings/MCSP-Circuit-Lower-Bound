import MCSP613.Support

/-! The elementary Hamming distance identities needed in the grouping argument. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ}

theorem hd_symm (x y : Address n) : hd x y = hd y x := by
  unfold hd
  congr 1
  ext i
  simp [ne_comm]

theorem hd_triangle (x y z : Address n) : hd x z ≤ hd x y + hd y z := by
  unfold hd
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  have h := (mem_filter.mp hi).2
  by_cases hxy : x i = y i
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun e => h (hxy.trans e)⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hxy⟩)

theorem hd_positive {x y : Address n} (h : x ≠ y) : 0 < hd x y := by
  apply card_pos.mpr
  by_contra hn
  exact h (funext fun i => by
    by_contra hi
    exact hn ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)

def addressParity (x : Address n) : ℕ := hd x (fun _ => false) % 2

theorem hd_parity (x y : Address n) : hd x y % 2 = 0 ↔ addressParity x = addressParity y := by
  have eq : hd x (fun _ => false) + hd y (fun _ => false) =
      hd x y + 2 * (univ.filter fun i => x i = true ∧ y i = true).card := by
    unfold hd
    have to_sum (p : Fin n → Prop) [DecidablePred p] :
        (univ.filter p).card = ∑ i : Fin n, if p i then 1 else 0 := by rw [sum_boole,Nat.cast_id]
    rw [to_sum,to_sum,to_sum,to_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases x i <;> cases y i <;> norm_num
  unfold addressParity
  omega

theorem addressParity_cases (x : Address n) : addressParity x = 0 ∨ addressParity x = 1 := by
  unfold addressParity
  omega

end
end MCSP613
