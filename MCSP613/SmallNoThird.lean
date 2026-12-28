import MCSP613.SmallNoTwo
namespace MCSP613.NoProof
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ}

/-- First gate keeps j, second gate consumes a,b and writes a, third gate consumes d,e. -/
def ThirdTest (A : Finset (Fin n)) (p : Address n) (S : Finset (Address n)) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ f : Op, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ h : Op,
    ∀ d ∈ A.erase b, ∀ e ∈ A.erase b, d ≠ e → ∀ k : Op,
    ∃ t ∈ S, ∃ u ∉ S, cube A p u ∧
      let l := overwrite a b h (overwrite i j f t)
      let r := overwrite a b h (overwrite i j f u)
      (∀ v ∈ A.erase b, v ≠ d → v ≠ e → l v = r v) ∧ k (l d) (l e) = k (r d) (r e)
def OneTest (A : Finset (Fin n)) (p : Address n) (S : Finset (Address n)) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ f : Op,
    ∃ t ∈ S, ∃ u ∉ S, cube A p u ∧ collision i j f t u

end
end MCSP613.NoProof
