import MCSP613.Fusion

/-! All directly nonlinear positions yield a triple except possibly those
with one consumer, one successor and no private computed companion. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

def exceptional (c : Decision n g) (x : Address n) :=
  ∃ j ∈ corners c, Sum.inl x ∈ parents c j ∧
    (∀ i, Sum.inl x ∈ parents c i → i = j) ∧
    (∃ w, exclusive c j w) ∧ ¬ ∃ h, exclusive c h j

def exceptions (c : Decision n g) := (direct c).filter (exceptional c)

private theorem triple_card (j i l : Fin g) (h1 : j ≠ i) (h2 : j ≠ l) (h3 : i ≠ l) :
    ({j,i,l} : Finset (Fin g)).card = 3 := by simp [h1,h2,h3]

theorem choose_shape (hc : Optimal n c) (x : Address n) (he : ¬exceptional c x)
    (j : Fin g) (hj : j ∈ corners c) (hx : Sum.inl x ∈ parents c j) (ho : c.2.1 ≠ node j) :
    ∃ T : Finset (Fin g), T.card = 3 ∧ (ordinaryCase c x j T ∨ privateCase c j T) := by
  obtain ⟨w,hw⟩ := has_consumer hc j ho
  have hlt := gate_before hc.1.1 hw
  by_cases hd : ∃ i, Sum.inl x ∈ parents c i ∧ i ≠ j
  · obtain ⟨i,hi,hij⟩ := hd
    have hother : ∃ l, node j ∈ parents c l ∧ l ≠ i := by
      by_contra hn
      push_neg at hn
      have eq := hn w hw
      subst i
      exact no_fusion hc j w x hx hi ⟨hw,ho,hn⟩
    obtain ⟨l,hl,hli⟩ := hother
    exact ⟨{j,i,l},triple_card j i l hij.symm (gate_before hc.1.1 hl).ne hli.symm,
      Or.inl ⟨i,l,rfl,Or.inl hi,Or.inr hl⟩⟩
  push_neg at hd
  by_cases ha : ∃ l, node j ∈ parents c l ∧ l ≠ w
  · obtain ⟨l,hl,hne⟩ := ha
    exact ⟨{j,w,l},triple_card j w l hlt.ne (gate_before hc.1.1 hl).ne hne.symm,
      Or.inl ⟨w,l,rfl,Or.inr hw,Or.inr hl⟩⟩
  push_neg at ha
  have hp : ∃ h, exclusive c h j := by
    by_contra h
    exact he ⟨j,hj,hx,hd,⟨w,hw,ho,ha⟩,h⟩
  obtain ⟨h,hh⟩ := hp
  have l := gate_before hc.1.1 hh.1
  exact ⟨{j,h,w},triple_card j h w l.ne.symm hlt.ne (l.trans hlt).ne,
    Or.inr ⟨h,w,rfl,hh,hw⟩⟩

theorem candidates_exist (hc : Optimal n c) (hs : desc n + 1 < size n)
    (hb : ((exceptions c).card:ℝ) ≤ 16 + 2 * ((g:ℝ) - 2 * size n + 4)) :
    Nonempty (Candidates c) := by
  obtain ⟨K⟩ := corner_exists hc
  let pool := direct c \ exceptions c
  have hg : 0 < g := by
    have h := sparse_count hc.1
    have hle : L c ≤ g := by simpa using card_le_univ (corners c)
    omega
  have aux (x : Address n) : ∃ (j : Fin g) (b : Bool) (T : Finset (Fin g)),
      x ∈ pool → T.card = 3 ∧ Sum.inl x ∈ parents c j ∧
        Frozen c (fun t => t x = b) j ∧ (ordinaryCase c x j T ∨ privateCase c j T) := by
    by_cases hx : x ∈ pool
    · obtain ⟨hd,he⟩ := mem_sdiff.mp hx
      have hn : ¬exceptional c x := fun h => he (mem_filter.mpr ⟨hd,h⟩)
      obtain ⟨_,j,hj,h⟩ := mem_filter.mp hd
      have ht : Sum.inl x ∈ parents c j := by
        simp only [parents,mem_insert,mem_singleton]
        exact h.imp Eq.symm Eq.symm
      obtain ⟨b,hb⟩ := forced_pin K hc.1.1 x j hj ht
      obtain ⟨T,htc,hform⟩ := choose_shape hc x hn j hj ht (not_forced_output hc.1 hs x b j hb)
      exact ⟨j,b,T,fun _ => ⟨htc,ht,hb,hform⟩⟩
    exact ⟨⟨0,hg⟩,false,∅,fun h => (hx h).elim⟩
  choose j b T h using aux
  refine ⟨⟨pool,sdiff_subset,?_,j,b,T,fun x hx => (h x hx).1,fun x hx => (h x hx).2.1,
    fun x hx => (h x hx).2.2.1,fun x hx => (h x hx).2.2.2⟩⟩
  have hc' : pool.card + (exceptions c).card = p c :=
    card_sdiff_add_card_eq_card (show exceptions c ⊆ direct c from filter_subset _ _)
  rw [← hc',Nat.cast_add]; linarith

end
end MCSP613
