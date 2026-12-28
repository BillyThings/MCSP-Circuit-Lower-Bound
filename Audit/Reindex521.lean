import Resolve521

/-! An independent reindexing proof. First choose one source and polarity
for each live wire. Then simulate the kept gates in increasing order. -/
namespace Reindex521
noncomputable section
open MCSP613 Resolve521 Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {T B : Finset (Fin g)} {P : Table n → Prop}

def enum (T : Finset (Fin g)) := Tᶜ.orderIsoOfFin rfl

def back (T : Finset (Fin g)) : Site n Tᶜ.card → Site n g
  | .inl a => .inl a
  | .inr (.inl j) => node ((enum T) j).val
  | .inr (.inr _) => .inr (.inr ())

theorem source (w : Site n g) (ok : live T w) : ∃ r, back T r = w := by
  rcases w with a|(j|u)
  · exact ⟨.inl a,rfl⟩
  · let v : ↥Tᶜ := ⟨j,mem_compl.mpr (fun h => ok j h rfl)⟩
    exact ⟨node ((enum T).symm v),
      congrArg (fun k : ↥Tᶜ => node (n := n) k.val) ((enum T).apply_symm_apply v)⟩
  · exact ⟨.inr (.inr ()),rfl⟩

theorem earlier (w : Site n Tᶜ.card) (j : Fin Tᶜ.card)
    (lt : level (back T w) < level (node (n := n) ((enum T) j).val)) :
    available j.val w := by
  rcases w with a|(k|u)
  · trivial
  · apply (enum T).lt_iff_lt.mp
    exact Nat.lt_of_succ_lt_succ lt
  · trivial

/-- A single substitution map valid on every table satisfying P. -/
theorem substitute (pl : Plan c T B P) :
    ∃ r : Site n g → Site n Tᶜ.card × Bool, ∀ v, live B v →
      level (back T (r v).1) ≤ level v ∧
      ∀ t, P t → onInput c t v = xor (onInput c t (back T (r v).1)) (r v).2 := by
  suffices ∀ v : Site n g, ∃ r : Site n Tᶜ.card × Bool, live B v →
      level (back T r.1) ≤ level v ∧
      ∀ t, P t → onInput c t v = xor (onInput c t (back T r.1)) r.2 from
    let ⟨f,hf⟩ := Classical.axiomOfChoice this
    ⟨f,hf⟩
  intro v
  by_cases h : live B v
  · obtain ⟨z,hz,le,b,e⟩ := resolve pl v h
    obtain ⟨w,rfl⟩ := source z hz
    exact ⟨(w,b),fun _ => ⟨le,e⟩⟩
  · exact ⟨(.inr (.inr ()),false),fun hv => (h hv).elim⟩

theorem read_back (d : Decision n Tᶜ.card) (t : Table n) (j : ℕ)
    (ih : ∀ i : Fin Tᶜ.card, i.val < j → run d t Tᶜ.card i = run c t g ((enum T) i).val)
    (w : Site n Tᶜ.card) (h : available j w) :
    onInput d t w = onInput c t (back T w) := by
  rcases w with a|(i|u)
  · rfl
  · exact ih i h
  · rfl

/-- One circuit for every permitted completion, preserving all retained slot values. -/
theorem rebuild (hc : Ordered c) (pl : Plan c T B P) :
    ∃ d : Decision n Tᶜ.card, Ordered d ∧ ∀ t, P t →
      eval d t = eval c t ∧ ∀ j, run d t Tᶜ.card j = run c t g ((enum T) j).val := by
  obtain ⟨r,hr⟩ := substitute pl
  let shift := fun a : Gate (Address n) g =>
    ((r a.1).1,(r a.2.1).1, fun x y => a.2.2 (xor x (r a.1).2) (xor y (r a.2.1).2))
  let d : Decision n Tᶜ.card := (fun j => shift (c.1 ((enum T) j).val),
    (r c.2.1).1,xor (r c.2.1).2 c.2.2)
  have info (j : Fin Tᶜ.card) (w : Site n g) (hw : w ∈ parents c ((enum T) j).val) :
      available j.val (r w).1 ∧ ∀ t, P t → onInput c t w = xor (onInput c t (back T (r w).1)) (r w).2 := by
    obtain ⟨le,h⟩ := hr w (pl.kept _ (mem_compl.mp ((enum T) j).property) _ hw)
    exact ⟨earlier (T := T) _ j (le.trans_lt (parent_lower hc hw)),h⟩
  have hl (j) := info j (c.1 ((enum T) j).val).1 (by simp [parents])
  have hb (j) := info j (c.1 ((enum T) j).val).2.1 (by simp [parents])
  have hd : Ordered d := fun j => ⟨(hl j).1,(hb j).1⟩
  refine ⟨d,hd,?_⟩
  intro t ht
  have matchRun (j : Fin Tᶜ.card) : run d t Tᶜ.card j = run c t g ((enum T) j).val := by
    induction j using (measure (fun k : Fin Tᶜ.card => k.val)).wf.induction with
    | h j ih =>
      have reads (w : Site n g) (hw : w ∈ parents c ((enum T) j).val) :
          onInput c t w = xor (onInput d t (r w).1) (r w).2 := by
        have a := info j w hw
        rw [read_back (T := T) (c := c) d t j.val ih _ a.1]
        exact a.2 t ht
      rw [gate_eval hd t j,gate_eval hc t ((enum T) j).val]
      have l := reads (c.1 ((enum T) j).val).1 (by simp [parents])
      have q := reads (c.1 ((enum T) j).val).2.1 (by simp [parents])
      unfold onInput at l q
      rw [l,q]
  refine ⟨?_,matchRun⟩
  have ho := (hr _ pl.out).2 t ht
  have avail : available Tᶜ.card (r c.2.1).1 := by
    generalize (r c.2.1).1 = w
    rcases w with a|(i|z)
    · trivial
    · exact i.isLt
    · trivial
  rw [← read_back (T := T) (c := c) d t Tᶜ.card (fun i _ => matchRun i) _ avail] at ho
  change xor (onInput d t (r c.2.1).1) (xor (r c.2.1).2 c.2.2) = xor (onInput c t c.2.1) c.2.2
  rw [ho,Bool.xor_assoc]

theorem compress (hc : Ordered c) (ht : ∀ i ∈ T, Removable c T P i) :
    ∃ r : ℕ, r + T.card = g ∧ ∃ d : Decision n r, Ordered d ∧
      ∀ t, P t → eval d t = eval c t := by
  obtain ⟨d,hd,h⟩ := rebuild hc (of_rev27 hc ht)
  exact ⟨Tᶜ.card,by simp,d,hd,fun t ht => (h t ht).1⟩

end
end Reindex521
#check Reindex521.rebuild
#print axioms Reindex521.compress
