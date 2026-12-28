import MCSP613.TwoPaths

/-! Step 5.20. Two sensitive columns force a signed copy or a parity gate.
The sole-use hypothesis rules out feedback through the second operand.
Visibility of the second input is unnecessary in both cases. -/
namespace Corner520
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {u v : Site n g} {i : Fin g}
variable {s : Finset (Address n)} {x y : Address n}

/-- Even a computed operand with arbitrary reuse is unchanged when x alone changes. -/
theorem upstream (ord : Ordered c) (h : Sole c (.inl x) i)
    (hu : u ∈ parents c i) (hne : Sum.inl x ≠ u)
    {t r : Table n} (agree : ∀ a, a ≠ x → t a = r a) : onInput c t u = onInput c r u := by
  suffices aux : ∀ w : Site n g, level w < level (node (n := n) i) →
      Sum.inl x ≠ w → onInput c t w = onInput c r w from aux u (parent_lower ord hu) hne
  intro w
  induction w using (measure (level (n := n) (g := g))).wf.induction with
  | h w ih =>
    intro lt ne
    rcases w with a|(j|z)
    · exact agree a (fun e => ne (congrArg Sum.inl e.symm))
    · by_contra bad
      obtain ⟨v,hv,change⟩ := changed_parent ord (i := j) bad
      have lv := parent_lower ord hv
      apply change
      apply ih v lv (lv.trans lt)
      intro e
      subst v
      have eq := h.uniq j hv
      subst j
      exact lt_irrefl _ lt
    · rfl

/-- No assumption on the truth table. A gate sensitive in both columns
can only be a parity gate or a signed projection onto its first pin. -/
theorem both_columns (f : Op) (sensitive : ∀ b : Bool, f false b ≠ f true b) :
    parityGate f ∨ ∃ sign : Bool, ∀ a b : Bool, f a b = xor a sign := by
  have col (a b : Bool) : f a b = xor a (f false b) := by
    cases a
    · exact (Bool.false_xor _).symm
    · simpa only [Bool.true_xor] using Bool.eq_not_of_ne (Ne.symm (sensitive b))
  by_cases eq : f false false = f false true
  · right
    refine ⟨f false false,fun a b => ?_⟩
    rw [col]
    cases b <;> simp only [eq]
  left
  refine ⟨f false false,fun a b => ?_⟩
  rw [col]
  have h := Bool.eq_not_of_ne (Ne.symm eq)
  cases b <;> cases a <;> simp [h]

/-- Put x first in the local truth table without changing its parity class. -/
theorem ordered_op (ord : Ordered c) (h : Sole c (.inl x) i)
    (hu : u ∈ parents c i) (hne : Sum.inl x ≠ u) :
    ∃ f : Op, (parityGate f → parityGate (c.1 i).2.2) ∧
      ∀ t, onInput c t (node i) = f (t x) (onInput c t u) := by
  have raw := h.pin
  simp only [parents,mem_insert,mem_singleton] at raw hu
  rcases raw with hl|hr
  · have right := hu.resolve_left (fun e => hne (hl.trans e.symm))
    refine ⟨(c.1 i).2.2,id,fun t => ?_⟩
    rw [node_eval ord,← hl,← right]
    rfl
  · have left := hu.resolve_right (fun e => hne (hr.trans e.symm))
    refine ⟨fun a b => (c.1 i).2.2 b a,?_,fun t => ?_⟩
    · rintro ⟨b,hb⟩
      refine ⟨b,fun a d => ?_⟩
      simpa only [Bool.xor_comm d a] using hb d a
    · rw [node_eval ord,← hr,← left]
      rfl

/-- Two backgrounds with different companion values and sensitive x.
The backgrounds need not be independent. -/
theorem two_transmissions (ord : Ordered c) (h : Sole c (.inl x) i)
    (hu : u ∈ parents c i) (hne : Sum.inl x ≠ u) (A B : Finset (Address n))
    (a : onInput c (marked A) (node i) ≠ onInput c (marked (insert x A)) (node i))
    (b : onInput c (marked B) (node i) ≠ onInput c (marked (insert x B)) (node i))
    (different : onInput c (marked A) u ≠ onInput c (marked B) u) :
    parityGate (c.1 i).2.2 ∨ ∃ sign : Bool, ∀ t, onInput c t (node i) = xor (t x) sign := by
  obtain ⟨f,hf,rule⟩ := ordered_op ord h hu hne
  have col (C : Finset (Address n))
      (ch : onInput c (marked C) (node i) ≠ onInput c (marked (insert x C)) (node i)) :
      f false (onInput c (marked C) u) ≠ f true (onInput c (marked C) u) := by
    have stable : onInput c (marked C) u = onInput c (marked (insert x C)) u :=
      upstream ord h hu hne (fun z hz => by simp [marked,hz])
    rw [rule,rule,← stable] at ch
    intro eq
    apply ch
    cases marked C x <;> cases marked (insert x C) x <;> simp only [eq]
  have all (v : Bool) : f false v ≠ f true v := by
    by_cases equ : v = onInput c (marked A) u
    · exact equ.symm ▸ col A a
    have eq := opposite_same _ _ _ equ (Ne.symm different)
    exact eq.symm ▸ col B b
  rcases both_columns f all with hp|⟨sign,copy⟩
  · exact Or.inl (hf hp)
  exact Or.inr ⟨sign,fun t => (rule t).trans (copy _ _)⟩

/-- The close case uses only the XNOR witness. It needs no assumption
about either empty-to-singleton change. -/
theorem near_forces (hc : CorrectOn s c) (W : Witnesses s)
    (h : Sole c (.inl x) i) (hu : u ∈ parents c i) (hne : Sum.inl x ≠ u)
    (p : Walk c (.inl y) u) (xf : x ∉ s) (yf : y ∉ s) (near : hd x y ≤ 3) :
    parityGate (c.1 i).2.2 ∨ ∃ sign : Bool, ∀ t, onInput c t (node i) = xor (t x) sign := by
  have hxy : x ≠ y := by
    intro e
    subst y
    exact hne (p.at_pin hc.1 h hu)
  obtain ⟨A,ha,_,_,h0,h1,h2,h3⟩ := W.contexts x y hxy near true
  have v0 := (verdict hc ha).mpr h0
  have vx := mt (verdict hc (A := insert x A) (by simp [xf,ha])).mp h1
  have vy := mt (verdict hc (A := insert y A) (by simp [yf,ha])).mp h2
  have vxy := (verdict hc (A := insert x (insert y A)) (by simp [xf,yf,ha])).mpr (h3.mpr rfl)
  have px : Walk c (.inl x) (node i) := .step h (.stay _)
  exact two_transmissions hc.1 h hu hne A (insert y A)
    (through hc.1 px A (fun e => vx (e.symm.trans v0)))
    (through hc.1 px (insert y A) (fun e => vy (e.trans vxy)))
    (through hc.1 p A (fun e => vy (e.symm.trans v0)))

/-- Changing y in the presence of x must reach u. Removing x leaves u
unchanged at both ends, so y is visible there even on the empty background. -/
theorem reveal_other (ord : Ordered c) (h : Sole c (.inl x) i)
    (hu : u ∈ parents c i) (hne : Sum.inl x ≠ u) (p : Walk c (.inl y) u)
    (change : eval c (marked {x}) ≠ eval c (marked {x,y})) : ¬ Hidden c y u := by
  have left : onInput c (marked {x}) u = onInput c (marked ∅) u :=
    upstream ord h hu hne (fun z hz => by simp [marked,hz])
  have right : onInput c (marked {x,y}) u = onInput c (marked {y}) u :=
    upstream ord h hu hne (fun z hz => by simp [marked,hz])
  rw [pair_comm x y] at change right
  intro same
  exact through ord p {x} change (left.trans (same.trans right.symm))

/-- Two differing singleton-to-pair verdicts suffice. The only
singleton visibility premise concerns x at the gate itself. -/
theorem far_forces (ord : Ordered c) (h : Sole c (.inl x) i)
    (hu : u ∈ parents c i) (hne : Sum.inl x ≠ u) (p : Walk c (.inl y) u)
    (xx : ¬ Hidden c x (node i))
    (cx : eval c (marked {x}) ≠ eval c (marked {x,y}))
    (cy : eval c (marked {y}) ≠ eval c (marked {x,y})) :
    parityGate (c.1 i).2.2 ∨ ∃ sign : Bool, ∀ t, onInput c t (node i) = xor (t x) sign := by
  have px : Walk c (.inl x) (node i) := .step h (.stay _)
  exact two_transmissions ord h hu hne ∅ {y} xx (through ord px {y} cy)
    (reveal_other ord h hu hne p cx)

/-- Before any minimum-size argument, a non-parity gate in this
configuration is a signed copy of x, even on tables outside the pins. -/
theorem forced_copy (hc : CorrectOn s c) (W : Witnesses s) (no : SmallNo n)
    (hi : i ∈ corners c) (h : Sole c (.inl x) i)
    (hu : u ∈ parents c i) (hne : Sum.inl x ≠ u) (p : Walk c (.inl y) u)
    (xf : x ∉ s) (yf : y ∉ s) (xx : ¬ Hidden c x (node i)) :
    ∃ sign : Bool, ∀ t, onInput c t (node i) = xor (t x) sign := by
  have np : ¬ parityGate (c.1 i).2.2 :=
    fun hp => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hp⟩)
  by_cases near : hd x y ≤ 3
  · exact (near_forces hc W h hu hne p xf yf near).resolve_left np
  have sx := singleton_yes hc W xf
  have sy := singleton_yes hc W yf
  have pair := distant_no hc no xf yf (by omega)
  exact (far_forces hc.1 h hu hne p xx (fun e => pair (e.symm.trans sx))
    (fun e => pair (e.symm.trans sy))).resolve_left np

/-- The stronger obstruction reaches every first destination, including
the hidden ones. Only the signed-copy case uses minimum size. -/
theorem incompatible_strong (hc : Optimal n c) (W : Witnesses (∅ : Finset (Address n)))
    (no : SmallNo n) (hi : i ∈ corners c) (h : Sole c (.inl x) i)
    (hu : u ∈ parents c i) (hne : Sum.inl x ≠ u) (p : Walk c (.inl y) u)
    (xx : ¬ Hidden c x (node i)) : False := by
  have valid : CorrectOn ∅ c := ⟨hc.1.1,fun t _ => hc.1.2 t⟩
  obtain ⟨sign,eq⟩ := forced_copy valid W no hi h hu hne p (by simp) (by simp) xx
  exact no_redundancy hc i ⟨.inl x,trivial,sign,eq⟩

theorem incompatible (hc : Optimal n c) (W : Witnesses (∅ : Finset (Address n)))
    (no : SmallNo n) (hi : i ∈ corners c) (h : Sole c (.inl x) i)
    (hu : u ∈ parents c i) (hne : Sum.inl x ≠ u) (p : Walk c (.inl y) u)
    (xx : ¬ Hidden c x (node i)) (_yy : ¬ Hidden c y u) : False :=
  incompatible_strong hc W no hi h hu hne p xx

end
end Corner520
#check Corner520.incompatible_strong
#print axioms Corner520.incompatible
