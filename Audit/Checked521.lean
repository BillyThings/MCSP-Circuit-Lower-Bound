import Joint521
import Pool521
import Controls521
import Budget520
import UniformAudit

/-! Join the deletion theorem to the two earlier estimates.
No packing size or collision bound enters this argument. -/
namespace Checked521
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n g Q : ℕ} {c : Decision n g}

theorem limit (hc : Decides n c) (D : Candidates c) (price : ResidualPrice n Q) :
    ∃ label : Address n → Fin Q × Fin Q,
    ∀ (s : Finset (Address n)), s ⊆ D.pool →
    ∀ b, (∀ x ∈ s, D.bit x = b) →
    (∃ y, ∀ x ∈ s, outside (label x) y) →
    (s.biUnion D.triple).card + 2 * size n ≤ g + 4 + 2 * s.card ∧
    (Separate s D.triple → s.card + 2 * size n ≤ g + 4) := by
  obtain ⟨label,h⟩ := price
  refine ⟨label,?_⟩
  intro s hs b hb reserve
  obtain ⟨r,hr,d,hd,he⟩ := Joint521.union_correct hc.1 D s hs
  have hp := h s b reserve d hd (by
    intro t ht
    rw [he t (fun x hx => (ht x hx).trans (hb x hx).symm)]
    exact hc.2 t)
  refine ⟨by omega,fun sep => ?_⟩
  have := Joint521.three_count D s hs sep
  omega

theorem integrated (hn : 112 ≤ n) (hc : Optimal n c) :
    ∃ D : Candidates c, D.pool = direct c \ exceptions c ∧
    (p c : ℝ) ≤ D.pool.card + 2 * ((g:ℝ) - 2 * size n + 4) ∧
    ∃ label : Address n → Fin (blocks n) × Fin (blocks n),
    ∀ (s : Finset (Address n)), s ⊆ D.pool →
    ∀ b, (∀ x ∈ s, D.bit x = b) →
    (∃ y, ∀ x ∈ s, outside (label x) y) →
    (s.biUnion D.triple).card + 2 * size n ≤ g + 4 + 2 * s.card ∧
    (Separate s D.triple → s.card + 2 * size n ≤ g + 4) := by
  obtain ⟨D,eq⟩ := Pool521.build hc (desc_small hn) (Budget520.original_target c hn hc)
  refine ⟨D,eq,?_,limit hc.1 D (UniformAudit.original_target n hn)⟩
  have k : D.pool.card + (exceptions c).card = p c := by
    rw [eq]
    exact card_sdiff_add_card_eq_card (show exceptions c ⊆ direct c from filter_subset _ _)
  rw [← k,Nat.cast_add]
  exact add_le_add le_rfl (Budget520.twice hn hc)

end
end Checked521
#check Checked521.integrated
#print axioms Checked521.integrated
