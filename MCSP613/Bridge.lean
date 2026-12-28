import MCSP613.Candidates

/-! Two intermediate estimates for deletion. The reserve
claim concerns arbitrary residual decision circuits. The other is a
bound on an explicitly defined set of exceptional input positions. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g Q : ℕ} {c : Decision n g}

def ResidualPrice (n Q : ℕ) : Prop :=
  ∃ label : Address n → Fin Q × Fin Q,
    ∀ (s : Finset (Address n)) (b : Bool),
    (∃ y, ∀ x ∈ s, outside (label x) y) →
    ∀ {r : ℕ} (d : Decision n r), Ordered d →
    (∀ t, pins s b t → (eval d t = true ↔ Yes n t)) →
      2 * size n ≤ r + 4 + 2 * s.card

def ExceptionBudget (c : Decision n g) : Prop :=
  ((exceptions c).card : ℝ) ≤ 16 + 2 * ((g:ℝ) - 2 * size n + 4)

theorem deletions_exist (hc : Optimal n c) (hs : desc n + 1 < size n)
    (price : ResidualPrice n Q) (budget : ExceptionBudget c) :
    Nonempty (Deletions g Q (direct c)) := by
  obtain ⟨D⟩ := candidates_exist hc hs budget
  obtain ⟨label,hlabel⟩ := price
  refine ⟨⟨D.pool,D.subset,D.exceptions,D.triple,D.three,collision_bound hc.1.1 D,
    D.bit,label,?_⟩⟩
  rintro s hs' he ⟨b,hb⟩ hy
  obtain ⟨r,hr,d,hd,hd'⟩ := simultaneous hc.1 D s hs' he b hb
  exact ⟨r,hr.le,hlabel s b hy d hd hd'⟩

end
end MCSP613
