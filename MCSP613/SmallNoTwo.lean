import MCSP613.SmallNoBasic

namespace MCSP613.NoProof
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ}

def overwrite (i j : Fin n) (f : Op) (x : Address n) : Address n :=
  Function.update x i (f (x i) (x j))

def collision (a b : Fin n) (h : Op) (t u : Address n) : Prop :=
  (∀ l, l ≠ a → l ≠ b → t l = u l) ∧ h (t a) (t b) = h (u a) (u b)

def TwoTest (A : Finset (Fin n)) (p : Address n) (S : Finset (Address n)) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ f : Op, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ h : Op,
    ∃ t ∈ S, ∃ u ∉ S, cube A p u ∧ collision a b h (overwrite i j f t) (overwrite i j f u)

end
end MCSP613.NoProof
