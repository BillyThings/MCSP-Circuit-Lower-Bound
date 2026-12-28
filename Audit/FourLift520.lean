import FourCheck520
import FourYes520
import Reject520
import ExtraContext

namespace FourLift520
noncomputable section
open MCSP613 MCSP613.NoProof MCSP613.NoProof.Check134 Finset
open scoped Classical
variable {n : ℕ}

/-- Any ordered pair at distance four determines an embedded Boolean
four-cube with the pair at its opposite corners. -/
theorem rename (x y : Address n) (hdxy : hd x y = 4) :
    ∃ (A : Finset (Fin n)) (e : C → Fin n) (word : W → Address n),
      A.card = 4 ∧ Function.Injective e ∧ (∀ i ∈ A, ∃ v, e v = i) ∧ (∀ v, e v ∈ A) ∧
      (∀ t, reflects x e (word t) t) ∧ (∀ t, cube A x (word t)) ∧
      Function.Injective word ∧ word ⟨false,false,false,false⟩ = x ∧
      word ⟨true,true,true,true⟩ = y := by
  let A := SmallYes.diff x y
  have ha : A.card = 4 := hdxy
  let E : C ≃ ↥A := Fintype.equivOfCardEq (by rw [Fintype.card_coe,ha]; decide)
  let e (v : C) := (E v).val
  have he : Function.Injective e := fun _ _ h => E.injective (Subtype.ext h)
  have cover (i) (hi : i ∈ A) : ∃ v, e v = i := by
    exact ⟨E.symm ⟨i,hi⟩,by simp [e]⟩
  let word (t : W) (i : Fin n) :=
    if hi : i ∈ A then xor (x i) (Check134.get t (E.symm ⟨i,hi⟩)) else x i
  have hw (t : W) : reflects x e (word t) t := by
    intro v
    simp [word,e,(E v).property,signed]
  have hc (t : W) : cube A x (word t) := by
    intro i hi
    simp [word,hi]
  have inj : Function.Injective word := by
    intro t u h
    have hget (v) : Check134.get t v = Check134.get u v := by
      have e' : signed x e v (Check134.get t v) = signed x e v (Check134.get u v) :=
        (hw t v).symm.trans ((congrFun h (e v)).trans (hw u v))
      unfold signed at e'
      cases hh : x (e v) <;> simp [hh] at e' <;> exact e'
    have h1 := hget .a
    have h2 := hget .b
    have h3 := hget .c
    have h4 := hget .d
    cases t; cases u; simp [Check134.get] at h1 h2 h3 h4 ⊢
    tauto
  refine ⟨A,e,word,ha,he,cover,fun v => (E v).property,hw,hc,inj,?_,?_⟩
  · funext i
    by_cases hi : i ∈ A
    · obtain ⟨v,rfl⟩ := cover i hi
      rw [hw]
      cases v <;> simp [Check134.get,signed]
    exact hc _ _ hi
  · funext i
    by_cases hi : i ∈ A
    · obtain ⟨v,rfl⟩ := cover i hi
      have ne := (SmallYes.mem_diff x y _).mp hi
      rw [hw,Bool.eq_not_of_ne ne.symm]
      cases v <;> simp [Check134.get,signed]
    rw [hc _ _ hi]
    exact Classical.byContradiction (fun ne => hi ((SmallYes.mem_diff _ _ _).mpr ne))

/-- The finite construction works at every pair where the distance is
four. The original n ≥ 112 threshold is unnecessary for the embedding. -/
theorem four_all : ExtraContext.FourContexts n := by
  intro x y hdxy
  obtain ⟨A,e,word,ha,he,cover,hi,hw,hc,inj,hx,hy⟩ := rename x y hdxy
  let S : Finset (Address n) := univ.filter fun z => ∃ t, FourCheck520.positive false t ∧ word t = z
  have hs (t) : word t ∈ S ↔ FourCheck520.positive false t := by
    simp [S,inj.eq_iff]
  have inside (z) (hz : z ∈ S) : cube A x z := by
    obtain ⟨t,_,rfl⟩ := (mem_filter.mp hz).2
    exact hc t
  have hne : S.Nonempty :=
    ⟨word ⟨true,true,false,false⟩,(hs _).mpr (Or.inl rfl)⟩
  have hs' (t) : word t ∈ insert x (insert y S) ↔ FourCheck520.positive true t := by
    simp only [mem_insert,hs,← hx,← hy,inj.eq_iff,FourCheck520.positive]
    simp only [Bool.false_eq_true,false_and,or_false,true_and]
    tauto
  have inside' (z) (hz : z ∈ insert x (insert y S)) : cube A x z := by
    simp only [mem_insert] at hz
    rcases hz with rfl|rfl|hz
    · exact fun _ _ => rfl
    · rw [← hy]
      exact hc _
    · exact inside z hz
  have hne' : (insert x (insert y S)).Nonempty := insert_nonempty _ _
  obtain ⟨left,right⟩ := FourYes520.both A x y S e he cover hi word hw hc hx hy hs inside
  refine ⟨S,?_,left,right,?_⟩
  · exact FourYes520.reject A x S ha inside hne
      (FourYes520.one_general false A x S e he cover word hw hc hs)
      (FourCheck520.third_general false A x S e he cover word hw hc hs)
  · exact FourYes520.reject A x _ ha inside' hne'
      (FourYes520.one_general true A x _ e he cover word hw hc hs')
      (FourCheck520.third_general true A x _ e he cover word hw hc hs')

theorem four (_hn : 112 ≤ n) : ExtraContext.FourContexts n := four_all

end
end FourLift520
#check FourLift520.four_all
#print axioms FourLift520.four
