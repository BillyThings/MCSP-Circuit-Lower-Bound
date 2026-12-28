import MCSP613.Groups134
import MCSP613.HardTwo
import MCSP613.SmallYesNo134

/-! Assemble the geometry and first collision lemmas into the small-support exclusions. -/
namespace MCSP613.NoProof
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ}

theorem d134_not_of_three (_hn : 112 ≤ n)
    (H : ∀ {A : Finset (Fin n)} {p : Address n} {S : Finset (Address n)},
      4 ≤ A.card → (∀ t ∈ S, cube A p t) → essential A p S →
      OneTest A p S → ThirdTest A p S → ¬hasGen A p S)
    (x y z : Address n) (hxy : hd x y = 1) (hxz : hd x z = 3) (hyz : hd y z = 4) :
    ¬ Yes n (marked {x,y,z}) :=
  d134_from_canonical third134 H x y z hxy hxz hyz

theorem smallNo_of_collisions (hn : 112 ≤ n)
    (h2 : ∀ {A : Finset (Fin n)} {p : Address n} {S : Finset (Address n)},
      3 ≤ A.card → (∀ t ∈ S, cube A p t) → essential A p S →
      TwoTest A p S → ¬hasGen A p S)
    (h3 : ∀ {A : Finset (Fin n)} {p : Address n} {S : Finset (Address n)},
      4 ≤ A.card → (∀ t ∈ S, cube A p t) → essential A p S →
      OneTest A p S → ThirdTest A p S → ¬hasGen A p S) : SmallNo n := by
  refine smallNo_of_hard hn ?_ (d134_not_of_three hn h3)
  intro A p S hs
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hs.many)
  obtain ⟨x,hx,_⟩ := hs.varies i hi false
  exact h2 hs.many hs.inside (hard_essential ⟨x,hx⟩ hs A hs.inside) (hard_two hs)

end
end MCSP613.NoProof
