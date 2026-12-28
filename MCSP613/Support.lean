import MCSP613.Destinations

namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ}

def marked (A : Finset (Address n)) : Table n := fun x => decide (x ∈ A)
def hd (x y : Address n) := (univ.filter (fun i => x i ≠ y i)).card

structure SmallNo (n : ℕ) : Prop where
  pair : ∀ x y : Address n, 4 ≤ hd x y → ¬ Yes n (marked {x,y})
  d222 : ∀ x y z : Address n, hd x y = 2 → hd x z = 2 → hd y z = 2 → ¬ Yes n (marked {x,y,z})
  d233 : ∀ x y z : Address n, hd x y = 2 → hd x z = 3 → hd y z = 3 → ¬ Yes n (marked {x,y,z})
  d134 : ∀ x y z : Address n, hd x y = 1 → hd x z = 3 → hd y z = 4 → ¬ Yes n (marked {x,y,z})
  isolated : ∀ x y z : Address n, 4 ≤ hd x z → (∃ i, x i = z i ∧ x i ≠ y i) →
    ¬ Yes n (marked {x,y,z})

structure Witnesses (s : Finset (Address n)) : Prop where
  one : ∀ x : Address n, Yes n (marked {x})
  far : ∀ x : Address n, ∃ y ∉ s, 4 ≤ hd x y
  contexts : ∀ x y : Address n, x ≠ y → hd x y ≤ 3 →
    ∀ k : Bool, ∃ a : Finset (Address n), Disjoint a s ∧ x ∉ a ∧ y ∉ a ∧
      Yes n (marked a) ∧ ¬ Yes n (marked (insert x a)) ∧ ¬ Yes n (marked (insert y a)) ∧
      (Yes n (marked (insert x (insert y a))) ↔ k = true)

end
end MCSP613
