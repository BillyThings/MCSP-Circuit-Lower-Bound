import MCSP613.SmallYesCore

/-! Signed equality gives pairs on one to three coordinates and the
product with a free bit. A three-bit parity class gives the other
shape needed by the XNOR context. -/
namespace MCSP613.SmallYes
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ}

def diff (x y : Address n) := univ.filter (fun i => x i ≠ y i)

@[simp] theorem mem_diff (x y : Address n) (i : Fin n) :
    i ∈ diff x y ↔ x i ≠ y i := by simp [diff]

theorem diff_inj (x : Address n) : Function.Injective (diff x) := by
  intro y z h
  funext i
  have e : x i ≠ y i ↔ x i ≠ z i := by rw [← mem_diff,h,mem_diff]
  cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp [hx,hy,hz] at e ⊢

@[simp] theorem diff_self (x : Address n) : diff x x = ∅ := by ext; simp

theorem diff_comm (x y : Address n) : diff x y = diff y x := by
  ext i; simp [ne_comm]

theorem diff_flip_insert {x y : Address n} {i : Fin n} (hi : i ∉ diff x y) :
    diff x (flip i y) = insert i (diff x y) := by
  have eq : x i = y i := by simpa using hi
  ext j
  by_cases h : j = i
  · subst j
    simp [flip,flipAt,eq]
  · simp [flip,flipAt,h]

theorem diff_flip_erase {x y : Address n} {i : Fin n} (hi : i ∈ diff x y) :
    diff x (flip i y) = (diff x y).erase i := by
  have eq : x i = !(y i) := Bool.eq_not_of_ne ((mem_diff _ _ _).mp hi)
  ext j
  by_cases h : j = i
  · subst j; simp [flip,flipAt,eq]
  · simp [flip,flipAt,h]

theorem diff_flip_both (x y : Address n) (i : Fin n) :
    diff (flip i x) (flip i y) = diff x y := by
  ext j
  by_cases h : j = i <;> simp [flip,flipAt,h]

theorem diff_subset {x z : Address n} {D : Finset (Fin n)} :
    (∀ i ∉ D, z i = x i) ↔ diff x z ⊆ D := by
  constructor
  · intro h i hi
    by_contra hn
    exact (mem_diff _ _ _).mp hi (h _ hn).symm
  · intro h i hi
    by_contra hn
    exact hi (h ((mem_diff _ _ _).mpr (Ne.symm hn)))

def uniform (x : Address n) (D : Finset (Fin n)) (z : Address n) :=
  (∀ i ∈ D, x i ≠ z i) ∨ (∀ i ∈ D, x i = z i)

theorem uniform_built (hn : 3 ≤ n) (x : Address n) (D : Finset (Fin n)) (h : D.card ≤ 3) :
    ∃ k ≤ D.card, Built k (uniform x D) := by
  rcases Nat.lt_or_eq_of_le h with h|h
  · rcases Nat.lt_or_eq_of_le (show D.card ≤ 2 by omega) with h|h
    · have eq : uniform x D = fun _ => True := by
        funext z
        apply propext
        refine iff_true_intro ?_
        by_cases ht : ∀ i ∈ D, x i = z i
        · exact Or.inr ht
        push_neg at ht
        obtain ⟨i,hi,hx⟩ := ht
        exact Or.inl fun j hj => (card_le_one.mp (by omega : D.card ≤ 1) i hi j hj) ▸ hx
      exact ⟨0,Nat.zero_le _,eq.symm ▸ built_true⟩
    · obtain ⟨i,j,_,e⟩ := card_eq_two.mp h
      let test := fun a b => decide ((x i = a) ↔ (x j = b))
      have eq : uniform x D = fun z => test (z i) (z j) = true := by
        funext z; apply propext
        simp only [e,uniform,forall_mem_insert,mem_singleton,forall_eq,test,decide_eq_true_eq]
        tauto
      exact ⟨1,by omega,eq.symm ▸ binary (by omega) i j test⟩
  obtain ⟨i,j,k,_,_,_,e⟩ := card_eq_three.mp h
  let f := fun a b => decide ((x i = a) ↔ (x j = b))
  let g := fun a b => decide ((x j = a) ↔ (x k = b))
  have eq : uniform x D = fun z => (f (z i) (z j) && g (z j) (z k)) = true := by
    funext z; apply propext
    simp only [e,uniform,forall_mem_insert,mem_singleton,forall_eq,f,g,Bool.and_eq_true,decide_eq_true_eq]
    tauto
  exact ⟨3,h.ge,eq.symm ▸ ternary hn i j k f g Bool.and⟩

theorem singleton_yes (x : Address n) : Yes n (marked {x}) := by
  apply finish built_true x ∅ (by simp)
  intro z
  simp [marked,funext_iff]

theorem pair_yes (hn : 3 ≤ n) (x y : Address n) (h : hd x y ≤ 3) :
    Yes n (marked {x,y}) := by
  obtain ⟨k,hk,hb⟩ := uniform_built hn x (diff x y) h
  apply finish hb x _ hk
  intro z
  rw [diff_subset]
  simp only [marked,decide_eq_true_eq,mem_insert,mem_singleton]
  constructor
  · rintro ⟨ha|ha,hs⟩
    · exact Or.inr (diff_inj x (Subset.antisymm hs fun i hi => (mem_diff _ _ _).mpr (ha i hi)))
    · exact Or.inl (funext fun i => by
        by_contra he; exact (Ne.symm he) (ha i (hs ((mem_diff _ _ _).mpr (Ne.symm he)))))
  · rintro (rfl|rfl)
    · exact ⟨Or.inr (fun _ _ => rfl),by simp⟩
    · exact ⟨Or.inl (fun _ h => (mem_diff _ _ _).mp h),Subset.rfl⟩

end
end MCSP613.SmallYes
