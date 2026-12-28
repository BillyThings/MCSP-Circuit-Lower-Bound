import MCSP613.Signals

/-! Raw parity layouts from semantic minimality. Only the original definitions
and ordered gate evaluation are used. All substitutions preserve the complete
truth table, even for wires read by arbitrarily many other gates. -/
namespace Layout523
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {α : Type} {n g : ℕ}

def Minimal (c : Net α g) :=
  Ordered c ∧ ∀ {k : ℕ} (d : Net α k), Ordered d → eval d = eval c → g ≤ k

def slot (i : Fin g) : Wire α g := .inr (.inl i)
def zeroWire : Wire α g := .inr (.inr ())

variable {c : Net α g}

def enum (s : Finset (Fin g)) := s.orderIsoOfFin rfl

/-- A representation in the new numbering. Its semantics use old slot values
in the selected order. No evaluation of the smaller circuit is assumed. -/
def Represents (c : Net α g) (s : Finset (Fin g)) (v : Wire α g)
    (t : Wire α s.card × Bool) :=
  (∀ j : Fin s.card, available ((enum s) j).val.val v → available j.val t.1) ∧
  ∀ x : α → Bool, read x (run c x g) v =
    xor (read x (fun j => run c x g ((enum s) j).val) t.1) t.2

theorem retained (s : Finset (Fin g)) (v : Wire α g)
    (h : ∀ i, v = slot i → i ∈ s) : ∃ t, Represents c s v t := by
  rcases v with a | (i|u)
  · exact ⟨(.inl a,false),fun _ _ => trivial,fun _ => (Bool.xor_false _).symm⟩
  · let j : Fin s.card := (enum s).symm ⟨i,h i rfl⟩
    have eq : ((enum s) j).val = i :=
      congrArg Subtype.val ((enum s).apply_symm_apply ⟨i,h i rfl⟩)
    refine ⟨(slot j,false),?_,?_⟩
    · intro k hk
      change j < k
      apply (enum s).lt_iff_lt.mp
      change ((enum s) j).val < ((enum s) k).val
      rw [eq]; exact hk
    · intro x
      change run c x g i = xor (run c x g ((enum s) j).val) false
      rw [eq,Bool.xor_false]
  · exact ⟨(zeroWire,false),fun _ _ => trivial,fun _ => rfl⟩

/-- Semantic retargeting works simultaneously for a complete collection of
representatives. Each surviving slot keeps its original value. -/
theorem rebuild (hc : Ordered c) (s : Finset (Fin g))
    (h : ∀ v, ∃ t, Represents c s v t) :
    ∃ d : Net α s.card, Ordered d ∧ eval d = eval c ∧
      ∀ x j, run d x s.card j = run c x g ((enum s) j).val := by
  choose r hr using h
  let lift (a : Gate α g) : Gate α s.card :=
    ((r a.1).1,(r a.2.1).1,fun x y => a.2.2 (xor x (r a.1).2) (xor y (r a.2.1).2))
  let d : Net α s.card :=
    (fun j => lift (c.1 ((enum s) j).val),(r c.2.1).1,xor (r c.2.1).2 c.2.2)
  have hd : Ordered d := fun j => ⟨(hr _).1 j (hc _).1,(hr _).1 j (hc _).2⟩
  have ok (x : α → Bool) (j : Fin s.card) :
      run d x s.card j = run c x g ((enum s) j).val := by
    induction j using (measure (fun i : Fin s.card => i.val)).wf.induction with
    | h j ih =>
      have eq (v) (hv : available ((enum s) j).val.val v) :
          read x (run c x g) v = xor (read x (run d x s.card) (r v).1) (r v).2 := by
        rw [(hr v).2 x]
        have ht := (hr v).1 j hv
        generalize (r v).1 = w at *
        rcases w with a|(i|u)
        · rfl
        · simp only [MCSP613.read, ih i ht]
        · rfl
      rw [gate_eval hd x j,gate_eval hc x ((enum s) j).val,
        eq _ (hc _).1, eq _ (hc _).2]
  refine ⟨d,hd,?_,ok⟩
  funext x
  have same : run d x s.card = fun j => run c x g ((enum s) j).val := funext (ok x)
  change xor (read x (run d x s.card) (r c.2.1).1) (xor (r c.2.1).2 c.2.2) =
    xor (read x (run c x g) c.2.1) c.2.2
  rw [same,(hr _).2 x,Bool.xor_assoc]

theorem fresh (hc : Minimal c) (i : Fin g) (u : Wire α g)
    (hu : available i.val u) (b : Bool) :
    ¬∀ x, run c x g i = xor (read x (run c x g) u) b := by
  intro eq
  let s := univ.erase i
  have safe (v : Wire α g) (ne : v ≠ slot i) : ∃ t, Represents c s v t := by
    apply retained s v
    rintro k rfl
    exact mem_erase.mpr ⟨fun e => ne (by rw [e]),mem_univ _⟩
  have sub (v : Wire α g) : ∃ t, Represents c s v t := by
    by_cases e : v = slot i
    · subst v
      obtain ⟨t,ht,et⟩ := safe u (by
        intro he
        rw [he] at hu
        exact lt_irrefl i.val hu)
      refine ⟨(t.1,xor t.2 b),fun j hj => ht j ?_,fun x => ?_⟩
      · rcases u with _ | (k|_)
        · trivial
        · exact lt_trans (show k.val < i.val from hu) hj
        · trivial
      · change run c x g i = _
        rw [eq x, et x, Bool.xor_assoc]
    · exact safe _ e
  obtain ⟨d,hd,he,_⟩ := rebuild hc.1 s sub
  have small : s.card < g := by
    rw [show s = (univ : Finset (Fin g)).erase i from rfl,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have := i.isLt
    omega
  exact (Nat.not_le.mpr small) (hc.2 d hd he)

theorem separated (hc : Minimal c) (i j : Fin g) (b : Bool)
    (he : ∀ x, run c x g i = xor (run c x g j) b) : i = j ∧ b = false := by
  have eq : i = j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · apply False.elim
      apply fresh hc j (slot i) lt b
      intro x
      change run c x g j = xor (run c x g i) b
      rw [he x,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    · exact eq
    · exact (fresh hc i (slot j) gt b he).elim
  subst j
  refine ⟨rfl,?_⟩
  have hf := he (fun _ => false)
  generalize run c (fun _ => false) g i = a at hf
  cases a <;> cases b <;> first | rfl | contradiction

/-- Every gate needs both its arguments, even when one measures actual
computation rather than syntactic dependence of the truth table. -/
theorem noUnary (hc : Minimal c) (i : Fin g) (u : Wire α g)
    (hu : available i.val u) (f : Bool → Bool) :
    ¬∀ x, run c x g i = f (read x (run c x g) u) := by
  intro eq
  by_cases same : f false = f true
  · apply fresh hc i zeroWire trivial (f false)
    intro x
    rw [eq x]
    cases read x (run c x g) u <;> simp [zeroWire,MCSP613.read,same]
  · apply fresh hc i u hu (f false)
    intro x
    rw [eq x]
    cases read x (run c x g) u <;> simp [Bool.eq_not_of_ne (Ne.symm same)]

theorem both (hc : Minimal c) (i : Fin g) :
    (c.1 i).1 ≠ zeroWire ∧ (c.1 i).2.1 ≠ zeroWire ∧ (c.1 i).1 ≠ (c.1 i).2.1 := by
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · apply noUnary hc i _ (hc.1 i).2 ((c.1 i).2.2 false)
    intro x
    rw [gate_eval hc.1 x i,e]
    rfl
  · apply noUnary hc i _ (hc.1 i).1 (fun a => (c.1 i).2.2 a false)
    intro x
    rw [gate_eval hc.1 x i,e]
    rfl
  · apply noUnary hc i _ (hc.1 i).2 (fun a => (c.1 i).2.2 a a)
    intro x
    rw [gate_eval hc.1 x i,e]

/-- Orientation is a convenience only. Pins may occur in either order. -/
def oriented (c : Net α g) (i : Fin g) (u v : Wire α g) :=
  ((c.1 i).1,(c.1 i).2.1) = (u,v) ∨ ((c.1 i).2.1,(c.1 i).1) = (u,v)

theorem base (hc : Ordered c) {i : Fin g} {u v : Wire α g}
    (h : oriented c i u v) (hop : parityGate (c.1 i).2.2) :
    ∃ b, ∀ x, run c x g i =
      xor (xor (read x (run c x g) u) (read x (run c x g) v)) b := by
  obtain ⟨b,hb⟩ := hop
  refine ⟨b,fun x => ?_⟩
  rw [gate_eval hc x i,hb]
  simp only [oriented,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · rw [Bool.xor_comm (read x _ _) (read x _ _)]

/-- Two parity gates with the same unordered inputs are impossible in a
minimum circuit, even when one is XOR and the other is XNOR. -/
theorem uniquePair (hc : Minimal c) {i j : Fin g} {u v : Wire α g}
    (hi : parityGate (c.1 i).2.2) (hj : parityGate (c.1 j).2.2)
    (pi : oriented c i u v) (pj : oriented c j u v) : i = j := by
  obtain ⟨a,ha⟩ := base hc.1 pi hi
  obtain ⟨b,hb⟩ := base hc.1 pj hj
  refine (separated hc i j (xor b a) (fun x => ?_)).1
  rw [ha x,hb x,Bool.xor_assoc _ b,← Bool.xor_assoc b,Bool.xor_self,Bool.false_xor]

section DecisionLayout
variable {d : Decision n g}

theorem pick (hd : Minimal d) (i : Fin g) (hi : i ∈ rawXor d) :
    ∃ a w, oriented d i (.inl a) (partner a w).2 ∧ w ≠ .inl a := by
  obtain ⟨hl,hr,ne⟩ := both hd i
  obtain ⟨_,a,pin⟩ := mem_filter.mp hi
  have aux (v : Wire (Address n) g) (hv : v ≠ zeroWire) (hn : v ≠ .inl a) :
      ∃ w : Address n ⊕ Fin g, v = (partner a w).2 ∧ w ≠ .inl a := by
    rcases v with x | (j|u)
    · refine ⟨.inl x,rfl,?_⟩
      intro e
      exact hn (congrArg Sum.inl (Sum.inl.inj e))
    · exact ⟨.inr j,rfl,by simp⟩
    · exact (hv rfl).elim
  rcases pin with p|p
  · obtain ⟨w,e,h⟩ := aux _ hr (p ▸ ne.symm)
    exact ⟨a,w,Or.inl (Prod.ext p e),h⟩
  · obtain ⟨w,e,h⟩ := aux _ hl (p ▸ ne)
    exact ⟨a,w,Or.inr (Prod.ext p e),h⟩

theorem layout_of_minimal (hd : Minimal d) : Nonempty (Layout d) := by
  have total (i : Fin g) :
      ∃ a w, i ∈ rawXor d → oriented d i (.inl a) (partner a w).2 ∧ w ≠ .inl a := by
    by_cases h : i ∈ rawXor d
    · obtain ⟨a,w,hw⟩ := pick hd i h
      exact ⟨a,w,fun _ => hw⟩
    · exact ⟨fun _ => false,.inr i,fun hi => (h hi).elim⟩
  choose a w hw using total
  refine ⟨⟨a,w,fun i h => (hw i h).1,fun i h => (hw i h).2,?_⟩⟩
  intro i hi j hj eqw eqa
  have parity (k) (hk : k ∈ rawXor d) : parityGate (d.1 k).2.2 :=
    (mem_filter.mp (show k ∈ allXor d from (mem_filter.mp hk).1)).2
  apply uniquePair hd (parity i hi) (parity j hj) (hw i hi).1
  rw [eqw,eqa]
  exact (hw j hj).1

theorem minimal (hd : Optimal n d) : Minimal d :=
  ⟨hd.1.1,fun e he eq => hd.2 e ⟨he,by rw [eq]; exact hd.1.2⟩⟩

theorem layout_exists (hc : Optimal n d) : Nonempty (Layout d) :=
  layout_of_minimal (minimal hc)
end DecisionLayout

section Reverse

/-- A layout alone permits two raw-raw gates with the same unordered
inputs if the two selected orientations differ. Both feed the final OR. -/
def a : Address 1 := fun _ => false
def b : Address 1 := fun _ => true
def left (i : Fin 3) := if i = 0 then a else b
def right (i : Fin 3) := if i = 0 then b else a

def swapped : Decision 1 3 :=
  (fun i => if i = 2 then (slot 0,slot 1,Bool.or)
    else (.inl (left i),.inl (right i),xor),slot 2,false)

theorem swapped_ordered : Ordered swapped := by
  intro i
  by_cases e : i = 2
  · subst i
    exact ⟨by change 0 < (2:ℕ); decide,by change 1 < (2:ℕ); decide⟩
  · simp [swapped,e,available]

theorem different : a ≠ b := by
  intro he
  exact Bool.false_ne_true (congrFun he 0)

theorem rows (i : Fin 3) : i ∈ rawXor swapped ↔ i ≠ 2 := by
  constructor
  · intro hi he
    obtain ⟨_,u,hu⟩ := mem_filter.mp hi
    subst i
    simp [touches,swapped,slot] at hu
  · intro he
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,false,?_⟩,left i,Or.inl ?_⟩
    · intro x y
      simp [swapped,he]
    · simp [swapped,he]

def reverseLayout : Layout swapped where
  raw := left
  other := fun i => .inl (right i)
  pins := by
    intro i hi
    exact Or.inl (by simp [swapped,(rows i).mp hi,partner])
  distinct := by
    intro i _
    by_cases h : i = 0
    · simpa [left,right,h] using different.symm
    · simpa [left,right,h] using different
  unique := by
    intro i hi j hj _ eq
    have pi := (rows i).mp hi
    have pj := (rows j).mp hj
    by_cases ei : i = 0
    · by_cases ej : j = 0
      · exact ei.trans ej.symm
      · exact (different (by simpa [left,ei,ej] using eq)).elim
    · by_cases ej : j = 0
      · exact (different.symm (by simpa [left,ei,ej] using eq)).elim
      · omega

theorem reversed :
    Ordered swapped ∧ Nonempty (Layout swapped) ∧
    (0 : Fin 3) ∈ rawXor swapped ∧ (1 : Fin 3) ∈ rawXor swapped ∧
    oriented swapped 0 (.inl a) (.inl b) ∧ oriented swapped 1 (.inl a) (.inl b) ∧
    (∀ t, run swapped t 3 0 = run swapped t 3 1) ∧ ¬ Minimal swapped ∧
    (∀ i ∈ rawXor swapped, variation (signal swapped i) = 1/2) := by
  have eq (t : Table 1) : run swapped t 3 0 = run swapped t 3 1 := Bool.xor_comm (t a) (t b)
  refine ⟨swapped_ordered,⟨reverseLayout⟩,(rows _).mpr (by decide),(rows _).mpr (by decide),
    Or.inl rfl,Or.inr rfl,eq,?_,?_⟩
  · intro hm
    have ident := separated hm 0 1 false (fun t => by rw [eq t,Bool.xor_false])
    exact (by decide : (0 : Fin 3) ≠ 1) ident.1
  · intro i hi
    have pi := (rows i).mp hi
    rcases (show i = 0 ∨ i = 1 by omega) with e|e
    · subst i
      exact pair_variation a b different
    · subst i
      exact pair_variation b a different.symm

end Reverse
end
end Layout523
#check Layout523.layout_exists
#check Layout523.uniquePair
#check Layout523.reversed
#print axioms Layout523.layout_exists
#print axioms Layout523.reversed
