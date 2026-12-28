import MCSP613.Meeting

/-! The XNOR and NOR witnesses force incompatible behaviour at a first
meeting. Two distant positions sharing a destination are both invisible. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {u v w d : Site n g} {i j : Fin g}
variable {s A B : Finset (Address n)} {x y z : Address n}

theorem two_changes (hc : Ordered c) (p : Walk c (.inl x) d) (q : Walk c (.inl y) d)
    (A : Finset (Address n)) (h : eval c (marked A) ≠ eval c (marked (insert x (insert y A)))) :
    onInput c (marked A) d ≠ onInput c (marked (insert x (insert y A))) d := by
  intro e
  refine h (cut_output hc ?_ e)
  intro l hl
  by_cases hy : l = y
  · exact hy.symm ▸ q
  have h' : marked A l = marked (insert y A) l := by simp [marked,hy]
  rw [h'] at hl
  exact (only_insert _ _ _ hl).symm ▸ p

theorem context_response (hc : CorrectOn s c) (W : Witnesses s) (hx : x ∉ s) (hy : y ∉ s)
    (hne : x ≠ y) (hl : hd x y ≤ 3)
    (a : Sole c u i) (b : Sole c v i) (ne : u ≠ v)
    (p : Walk c (.inl x) u) (q : Walk c (.inl y) v)
    (f : Op) (hf : ∀ t, onInput c t (node i) = f (onInput c t u) (onInput c t v)) (k : Bool) :
    ∃ l r, f l r ≠ f (!l) r ∧ f l r ≠ f l (!r) ∧ (f l r = f (!l) (!r) ↔ k = true) := by
  obtain ⟨A,ha,_,_,h0,hx',hy',hb⟩ := W.contexts x y hne hl k
  have e0 := (verdict hc ha).mpr h0
  have ex := mt (verdict hc (A := insert x A) (by simp [hx,ha])).mp hx'
  have ey := mt (verdict hc (A := insert y A) (by simp [hy,ha])).mp hy'
  have eb := (verdict hc (A := insert x (insert y A)) (by simp [hx,hy,ha])).trans hb
  have px := p.join (.step a (.stay _))
  have py := q.join (.step b (.stay _))
  have h1 := through hc.1 px A (fun e => ex (e.symm.trans e0))
  have h2 := through hc.1 py A (fun e => ey (e.symm.trans e0))
  have h3 : onInput c (marked A) (node i) =
      onInput c (marked (insert x (insert y A))) (node i) ↔ k = true := by
    constructor
    · intro e
      exact eb.mp ((Classical.byContradiction fun hn => two_changes hc.1 px py A hn e :
        eval c (marked A) = eval c (marked (insert x (insert y A)))).symm.trans e0)
    intro hk
    have h4 := through hc.1 px (insert y A) (fun e => ey (e.trans (eb.mpr hk)))
    exact opposite_same _ _ _ h2 (Ne.symm h4)
  rw [hf,hf,← off_insert hc.1 a b ne p A] at h1
  rw [hf,hf,← off_insert hc.1 b a ne.symm q A] at h2
  have ex' : onInput c (marked (insert x A)) u = !(onInput c (marked A) u) :=
    Bool.eq_not_of_ne (fun e => h1 (by rw [e]))
  have ey' : onInput c (marked (insert y A)) v = !(onInput c (marked A) v) :=
    Bool.eq_not_of_ne (fun e => h2 (by rw [e]))
  rw [hf,hf,← off_insert hc.1 a b ne p (insert y A),insert_comm x y,
    ← off_insert hc.1 b a ne.symm q (insert x A),ex',ey'] at h3
  rw [ex'] at h1
  rw [ey'] at h2
  exact ⟨_,_,h1,h2,h3⟩

theorem close_separate (hc : CorrectOn s c) (W : Witnesses s) (hx : x ∉ s) (hy : y ∉ s)
    (hne : x ≠ y) (p : Walk c (.inl x) d) (q : Walk c (.inl y) d) :
    4 ≤ hd x y := by
  by_contra! h
  obtain ⟨j,a,b,pa,pb,ha,hb,ne⟩ := meet_two hc.1 hne p q
  obtain ⟨f,hf⟩ := op_at hc.1 ha.pin hb.pin ne
  have step := context_response hc W hx hy hne (by omega) ha hb ne pa pb f hf
  obtain ⟨l,r,h1,h2,h3⟩ := step true
  obtain ⟨l',r',_,_,h4⟩ := step false
  have e := h3.mpr rfl
  have e' := opposite_same _ _ _ (Ne.symm h1) (Ne.symm h2)
  apply Bool.false_ne_true
  apply h4.mp
  have choice (x y : Bool) : x = y ∨ x = !y := by cases x <;> cases y <;> decide
  rcases choice l' l with h|h <;> rcases choice r' r with k|k <;>
    rw [h,k] <;> (try simp only [Bool.not_not]) <;> first | exact e | exact e.symm | exact e' | exact e'.symm

theorem unmarked_yes (hc : CorrectOn s c) : eval c (marked ∅) = true := by
  apply (verdict hc (disjoint_empty_left _)).mpr
  have h : marked (∅ : Finset (Address n)) = fun _ => false := by funext x; simp [marked]
  rw [h]
  exact constant_yes n false

theorem singleton_yes (hc : CorrectOn s c) (W : Witnesses s) (hx : x ∉ s) :
    eval c (marked {x}) = true :=
  (verdict hc (by simp [hx])).mpr (W.one x)

theorem distant_no (hc : CorrectOn s c) (no : SmallNo n) (hx : x ∉ s) (hy : y ∉ s)
    (h : 4 ≤ hd x y) : eval c (marked {x,y}) ≠ true :=
  mt (verdict hc (by simp [hx,hy])).mp (no.pair x y h)

def Hidden (c : Decision n g) (x : Address n) (w : Site n g) :=
  onInput c (marked ∅) w = onInput c (marked {x}) w

theorem shared_hidden (hc : CorrectOn s c) (W : Witnesses s) (no : SmallNo n)
    (hx : x ∉ s) (hy : y ∉ s) (hne : x ≠ y)
    (p : Walk c (.inl x) d) (q : Walk c (.inl y) d) : Hidden c x d := by
  have h := distant_no hc no hx hy (close_separate hc W hx hy hne p q)
  have e0 := two_changes hc.1 p q ∅ (fun e => h (e.symm.trans (unmarked_yes hc)))
  have ex := through hc.1 q {x} (fun e => h (by rw [pair_comm]; exact e.symm.trans (singleton_yes hc W hx)))
  rw [pair_comm y x] at ex
  exact opposite_same _ _ _ e0 ex

end
end MCSP613
