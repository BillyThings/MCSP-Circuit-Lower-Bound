import MCSP613.Branches

/-! A branch can be the other operand of at most one distinct raw
position per consuming gate. This converts the geometric visibility
question into the exact exceptional-position budget. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

def companions (c : Decision n g) (w : Site n g) :=
  univ.filter fun x : Address n =>
    Sum.inl x ≠ w ∧ ∃ i ∈ consumers c w, Sum.inl x ∈ parents c i

private theorem unique_companion (w : Site n g) (i : Fin g)
    (hw : w ∈ parents c i) {x y : Address n} (hx : Sum.inl x ∈ parents c i)
    (hy : Sum.inl y ∈ parents c i) (hnx : Sum.inl x ≠ w) (hny : Sum.inl y ≠ w) :
    x = y := by
  simp only [parents,mem_insert,mem_singleton] at hw hx hy
  rcases hw with rfl|rfl
  · exact Sum.inl.inj ((hx.resolve_left hnx).trans (hy.resolve_left hny).symm)
  · exact Sum.inl.inj ((hx.resolve_right hnx).trans (hy.resolve_right hny).symm)

theorem companions_bound (c : Decision n g) (w : Site n g) :
    (companions c w).card ≤ degree c w := by
  have aux (x : ↥(companions c w)) :
      ∃ i ∈ consumers c w, Sum.inl x.val ∈ parents c i := (mem_filter.mp x.property).2.2
  choose f hf hx using aux
  let e := fun x => (⟨f x,hf x⟩ : ↥(consumers c w))
  have inj : Function.Injective e := by
    intro x y he
    have eq : f x = f y := congrArg Subtype.val he
    apply Subtype.ext
    exact unique_companion w (f x) (mem_filter.mp (hf x)).2 (hx x) (eq.symm ▸ hx y)
      (mem_filter.mp x.property).2.1 (mem_filter.mp y.property).2.1
  have h := Fintype.card_le_of_injective e inj
  simp only [Fintype.card_coe] at h
  exact h.trans (Nat.le_add_right _ _)

/-- The chosen branches represent visible raw positions. At most eight
exceptional inputs can lack another, unchosen branch as a companion. -/
def VisibleSupply (c : Decision n g) : Prop :=
  ∃ v ⊆ branches c ∅, size n ≤ v.card + 7 ∧
    (exceptions c \ (branches c ∅ \ v).biUnion (companions c)).card ≤ 8

theorem budget_of_visibility (h : Covered c ∅) (visible : VisibleSupply c) :
    ExceptionBudget c := by
  obtain ⟨v,hv,hv',he⟩ := visible
  let other := branches c ∅ \ v
  let supplied := other.biUnion (companions c)
  have pin := pin_account ∅ h v hv
  change 2 * (size n + g) + 2*v.card + (∑ w ∈ other, degree c w) ≤ _ at pin
  rw [card_empty] at pin
  have hsup : supplied.card ≤ ∑ w ∈ other, degree c w :=
    card_biUnion_le.trans (sum_le_sum (fun w _ => companions_bound c w))
  have cover : exceptions c ⊆ (exceptions c \ supplied) ∪ supplied := by
    intro x hx
    by_cases hs : x ∈ supplied
    · exact mem_union_right _ hs
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hs⟩)
  have hcard := (card_le_card cover).trans (card_union_le _ _)
  change (exceptions c \ supplied).card ≤ 8 at he
  have hh : (exceptions c).card + 4*size n ≤ 24 + 2*g := by omega
  have hr : ((exceptions c).card:ℝ) + 4*size n ≤ 24 + 2*(g:ℝ) := by exact_mod_cast hh
  unfold ExceptionBudget; linarith

end
end MCSP613
