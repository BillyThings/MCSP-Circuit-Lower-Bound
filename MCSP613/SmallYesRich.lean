import MCSP613.SmallYesQuad

/-! Translate both endpoints using fresh coordinates. Richness is used
for the final flip even when the previous translation is pinned. -/
namespace MCSP613.SmallYes
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ} {s : Finset (Address n)}

theorem fresh (rich : Rich s) (x y : Address n) (m : ℕ)
    (hm : hd x y + m ≤ 7) :
    ∃ u v, (0 < m → u ∉ s ∧ v ∉ s) ∧ hd x u = m ∧ hd y v = m ∧
      diff u v = diff x y ∧ diff x u = diff y v ∧ Disjoint (diff x y) (diff x u) := by
  induction m with
  | zero =>
    refine ⟨x,y,by simp,?_,?_,rfl,by simp,by simp⟩ <;>
      change (diff _ _).card = 0 <;> simp
  | succ m ih =>
    obtain ⟨u,v,_,h1,h2,h3,h4,h5⟩ := ih (by omega)
    have hcard : (diff x y ∪ diff x u).card ≤ 6 := by
      rw [card_union_of_disjoint h5]
      change hd x y + hd x u ≤ 6
      omega
    obtain ⟨i,hi,hu,hv⟩ := rich u v _ hcard
    have hix : i ∉ diff x y := fun h => hi (mem_union_left _ h)
    have hiu : i ∉ diff x u := fun h => hi (mem_union_right _ h)
    have hiv : i ∉ diff y v := by rw [← h4]; exact hiu
    refine ⟨flip i u,flip i v,fun _ => ⟨hu,hv⟩,?_,?_,?_,?_,?_⟩
    · change (diff x (flip i u)).card = _
      rw [diff_flip_insert hiu,card_insert_of_not_mem hiu]; exact congrArg Nat.succ h1
    · change (diff y (flip i v)).card = _
      rw [diff_flip_insert hiv,card_insert_of_not_mem hiv]; exact congrArg Nat.succ h2
    · rw [diff_flip_both,h3]
    · rw [diff_flip_insert hiu,diff_flip_insert hiv,h4]
    · rw [diff_flip_insert hiu,disjoint_insert_right]
      exact ⟨hix,h5⟩

theorem bridge_hd (x y z : Address n) (h : Disjoint (diff x y) (diff y z)) :
    hd x z = hd x y + hd y z := by
  have he : diff x z = diff x y ∪ diff y z := by
    ext i
    have ha : i ∈ diff x y → i ∉ diff y z := fun h1 => disjoint_left.mp h h1
    simp only [mem_diff,mem_union] at ha ⊢
    cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp_all
  change (diff x z).card = _
  rw [he,card_union_of_disjoint h]
  rfl

theorem hd_rev (x y : Address n) : hd x y = hd y x := by
  change (diff x y).card = (diff y x).card
  rw [diff_comm]

theorem hd_neq {x y : Address n} (h : 0 < hd x y) : x ≠ y := by
  rintro rfl
  change 0 < (diff x x).card at h
  simp at h

theorem hd_pos {x y : Address n} (h : x ≠ y) : 0 < hd x y := by
  change 0 < (diff x y).card
  apply card_pos.mpr
  by_contra he
  exact h ((diff_inj x) (by rw [diff_self,not_nonempty_iff_eq_empty.mp he]))

theorem far_addr (rich : Rich s) (x : Address n) : ∃ y ∉ s, 4 ≤ hd x y := by
  obtain ⟨u,v,h,h1,_⟩ := fresh rich x x 4 (by
    change (diff x x).card + 4 ≤ 7
    simp)
  exact ⟨u,(h (by decide)).1,h1.ge⟩

def Context (s : Finset (Address n)) (x y : Address n) (k : Bool) :=
    ∃ a : Finset (Address n), Disjoint a s ∧ x ∉ a ∧ y ∉ a ∧
      Yes n (marked a) ∧ ¬ Yes n (marked (insert x a)) ∧ ¬ Yes n (marked (insert y a)) ∧
      (Yes n (marked (insert x (insert y a))) ↔ k = true)

theorem nor_context (no : SmallNo n) (rich : Rich s) (x y : Address n)
    (hne : x ≠ y) (hdxy : hd x y ≤ 3) : Context s x y false := by
  obtain ⟨u,v,hs,hxu,_,_,_,hdj⟩ := fresh rich x y 4 (by omega)
  have hyu : hd y u = hd y x + hd x u := bridge_hd _ _ _ (by rw [diff_comm y]; exact hdj)
  have dx := hd_neq (x := x) (y := u) (by omega)
  have dy := hd_neq (x := y) (y := u) (by omega)
  refine ⟨{u},by simpa using (hs (by decide)).1,by simpa using dx,by simpa using dy,singleton_yes u,
    no.pair x u hxu.ge,no.pair y u (by omega),?_⟩
  have hi : ∃ i, x i ≠ y i := by by_contra! e; exact hne (funext e)
  obtain ⟨i,hi⟩ := hi
  have he : x i = u i := by
    by_contra hh
    exact disjoint_left.mp hdj ((mem_diff _ _ _).mpr hi) ((mem_diff _ _ _).mpr hh)
  have hn := no.isolated x y u hxu.ge ⟨i,he,hi⟩
  exact iff_of_false hn (by decide)

end
end MCSP613.SmallYes
