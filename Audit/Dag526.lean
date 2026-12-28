import Pad526
import Mathlib.Data.Finset.Sort

/-! Number the gates of a directed acyclic graph in an arbitrary order.
Use the simultaneous gate equations. Recover the ordered model at the same
size by sorting the gates on their numbers of strict ancestors. -/
namespace Dag526
noncomputable section
open MCSP613 Pad526 Finset
open scoped Classical

variable {α : Type} {g : ℕ} {c : Net α g}

/-- A directed edge from a gate to a consumer. Pins may agree. -/
def edge (c : Net α g) (i j : Fin g) : Prop :=
  (c.1 j).1 = .inr (.inl i) ∨ (c.1 j).2.1 = .inr (.inl i)

def Acyclic (c : Net α g) : Prop :=
  ∀ i, ¬ Relation.TransGen (edge c) i i

/-- An arbitrary labelling, one circuit for the entire truth table,
and local Boolean equations for the assignment at each input. -/
def Computes {α : Type} (g : ℕ) (f : (α → Bool) → Bool) : Prop :=
  ∃ c : Net α g, Acyclic c ∧ ∀ x, ∃ z, Solves c x z ∧
    xor (MCSP613.read x z c.2.1) c.2.2 = f x

theorem ordered_acyclic (hc : Ordered c) : Acyclic c := by
  have inc (i j : Fin g) (h : edge c i j) : i.val < j.val := by
    rcases h with e|e
    · have h := (hc j).1
      rw [e] at h
      exact h
    · have h := (hc j).2
      rw [e] at h
      exact h
  have path (i j : Fin g) (h : Relation.TransGen (edge c) i j) : i.val < j.val := by
    induction h with
    | single h => exact inc _ _ h
    | tail _ h ih => exact lt_trans ih (inc _ _ h)
  exact fun i h => (lt_irrefl _) (path i i h)

def ancestors (c : Net α g) (i : Fin g) :=
  univ.filter (fun j => Relation.TransGen (edge c) j i)

theorem grow (hc : Acyclic c) {i j : Fin g} (h : edge c i j) :
    (ancestors c i).card < (ancestors c j).card := by
  apply card_lt_card
  constructor
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.tail h⟩
  · intro sub
    have hi : i ∈ ancestors c j := mem_filter.mpr ⟨mem_univ _,.single h⟩
    exact hc i (mem_filter.mp (sub hi)).2

def key (c : Net α g) (i : Fin g) := (ancestors c i).card * g + i.val

theorem key_lt {i j : Fin g} (h : (ancestors c i).card < (ancestors c j).card) :
    key c i < key c j := by
  have hl := Nat.mul_le_mul_right g (show (ancestors c i).card + 1 ≤ (ancestors c j).card from h)
  rw [Nat.add_mul,one_mul] at hl
  unfold key
  omega

theorem key_injective (c : Net α g) : Function.Injective (key c) := by
  intro i j he
  rcases lt_trichotomy (ancestors c i).card (ancestors c j).card with h | h | h
  · exact False.elim ((key_lt h).ne he)
  · unfold key at he
    rw [h] at he
    exact Fin.ext (Nat.add_left_cancel he)
  · exact False.elim ((key_lt h).ne he.symm)

theorem sort_gates (hc : Acyclic c) :
    ∃ e : Equiv.Perm (Fin g), ∀ i j, edge c i j → e i < e j := by
  let s := univ.image (key c)
  have hs : s.card = g := by
    rw [show s = univ.image (key c) from rfl,card_image_of_injective _ (key_injective c),
      card_univ,Fintype.card_fin]
  let put := fun i : Fin g => (⟨key c i,mem_image_of_mem _ (mem_univ _)⟩ : ↥s)
  have bij : Function.Bijective put := by
    constructor
    · intro i j he
      exact key_injective c (congrArg Subtype.val he)
    · intro a
      obtain ⟨i,_,eq⟩ := mem_image.mp a.property
      exact ⟨i,Subtype.ext eq⟩
  let rank := (s.orderIsoOfFin hs).symm
  refine ⟨(Equiv.ofBijective put bij).trans rank.toEquiv, ?_⟩
  intro i j h
  change rank (put i) < rank (put j)
  exact rank.lt_iff_lt.mpr (show key c i < key c j from key_lt (grow hc h))

def wire (e : Equiv.Perm (Fin g)) : Wire α g → Wire α g
  | .inl a => .inl a
  | .inr (.inl j) => .inr (.inl (e j))
  | .inr (.inr u) => .inr (.inr u)

def rename (e : Equiv.Perm (Fin g)) (c : Net α g) : Net α g :=
  (fun j => let v := c.1 (e.symm j)
            (wire e v.1,wire e v.2.1,v.2.2),
   wire e c.2.1,c.2.2)

theorem ordered_rename (e : Equiv.Perm (Fin g))
    (he : ∀ i j, edge c i j → e i < e j) : Ordered (rename e c) := by
  intro j
  have ready (w : Wire α g)
      (hw : (c.1 (e.symm j)).1 = w ∨ (c.1 (e.symm j)).2.1 = w) :
      available j.val (wire e w) := by
    rcases w with a | (i | u)
    · trivial
    · have h := he i (e.symm j) hw
      rw [e.apply_symm_apply] at h
      exact h
    · trivial
  exact ⟨ready _ (.inl rfl),ready _ (.inr rfl)⟩

theorem read_wire (e : Equiv.Perm (Fin g)) (x : α → Bool)
    (z : Fin g → Bool) (w : Wire α g) :
    MCSP613.read x (z ∘ e.symm) (wire e w) = MCSP613.read x z w := by
  rcases w with a | (i | u)
  · rfl
  · change z (e.symm (e i)) = z i
    rw [e.symm_apply_apply]
  · rfl

theorem solve_rename (e : Equiv.Perm (Fin g)) (x : α → Bool) (z : Fin g → Bool) :
    Solves (rename e c) x (z ∘ e.symm) ↔ Solves c x z := by
  unfold Solves
  simp only [rename,Function.comp_apply,read_wire]
  constructor
  · intro h i
    simpa only [e.symm_apply_apply] using h (e i)
  · exact fun h i => h (e.symm i)

theorem acyclic_unique (hc : Acyclic c) (x : α → Bool) :
    ∃! z, Solves c x z := by
  obtain ⟨e,he⟩ := sort_gates hc
  obtain ⟨y,hy,uniq⟩ := unique_solution (ordered_rename e he) x
  have eq : (y ∘ e) ∘ e.symm = y := by funext j; simp
  refine ⟨y ∘ e,(solve_rename e x _).mp (by rwa [eq]),?_⟩
  intro z hz
  have hz' := uniq _ ((solve_rename e x _).mpr hz)
  funext i
  simpa only [Function.comp_apply,e.symm_apply_apply] using congrFun hz' (e i)

/-- Sorting the wiring preserves the computed relation for every input
and both possible outputs. In particular the assignments always exist. -/
theorem normalise (hc : Acyclic c) :
    ∃ d : Net α g, Ordered d ∧ ∀ x b, eval d x = b ↔
      ∃ z, Solves c x z ∧ xor (MCSP613.read x z c.2.1) c.2.2 = b := by
  obtain ⟨e,he⟩ := sort_gates hc
  have hd := ordered_rename e he
  refine ⟨rename e c,hd,?_⟩
  intro x b
  rw [eval_iff hd]
  constructor
  · rintro ⟨y,hy,hb⟩
    have eq : (y ∘ e) ∘ e.symm = y := by funext j; simp
    refine ⟨y ∘ e, (solve_rename e x _).mp (by rwa [eq]),?_⟩
    rw [← read_wire e x (y ∘ e),eq]
    exact hb
  · rintro ⟨z,hz,hb⟩
    refine ⟨z ∘ e.symm,(solve_rename e x _).mpr hz,?_⟩
    simp only [rename,read_wire]
    exact hb

theorem iff_ordered {α : Type} (g : ℕ) (f : (α → Bool) → Bool) :
    Computes g f ↔ ∃ c : Net α g, Ordered c ∧ eval c = f := by
  constructor
  · rintro ⟨d,hd,hf⟩
    obtain ⟨c,hc,eq⟩ := normalise hd
    exact ⟨c,hc,funext fun x => (eq x (f x)).mpr (hf x)⟩
  · rintro ⟨c,hc,rfl⟩
    exact ⟨c,ordered_acyclic hc,fun x => (eval_iff hc x _).mp rfl⟩

theorem generator (n : ℕ) (t : Table n) :
    Yes n t ↔ ∃ k ≤ n, Computes k t := by
  simp only [yes_iff,iff_ordered]

end
end Dag526
#check Dag526.iff_ordered
#print axioms Dag526.generator
