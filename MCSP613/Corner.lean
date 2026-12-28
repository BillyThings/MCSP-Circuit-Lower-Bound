import MCSP613.Rows

/-! A minimum circuit cannot use a projection. Each remaining non-parity
gate has a unique exceptional corner. At any other input one pin suffices. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

def cornerOp (op : Op) (a b : Bool) :=
  ∀ x y, op x y = if x = a ∧ y = b then op a b else !(op a b)

private theorem classify (op : Op) :
    parityGate op ∨ (∃ a b, cornerOp op a b) ∨
    (∃ f : Bool → Bool, ∀ x y, op x y = f x) ∨
    (∃ f : Bool → Bool, ∀ x y, op x y = f y) := by
  let mk := fun (p q r s x y : Bool) => if x then (if y then s else r) else (if y then q else p)
  have eq : op = mk (op false false) (op false true) (op true false) (op true true) := by
    funext x y; cases x <;> cases y <;> rfl
  rw [eq]
  generalize op false false = p
  generalize op false true = q
  generalize op true false = r
  generalize op true true = s
  cases p <;> cases q <;> cases r <;> cases s <;>
    first
    | exact Or.inl ⟨false,by decide⟩
    | exact Or.inl ⟨true,by decide⟩
    | exact Or.inr (Or.inl ⟨false,false,by unfold cornerOp; decide⟩)
    | exact Or.inr (Or.inl ⟨false,true,by unfold cornerOp; decide⟩)
    | exact Or.inr (Or.inl ⟨true,false,by unfold cornerOp; decide⟩)
    | exact Or.inr (Or.inl ⟨true,true,by unfold cornerOp; decide⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨id,by decide⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨Bool.not,by decide⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨id,by decide⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨Bool.not,by decide⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨fun _ => false,by decide⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨fun _ => true,by decide⟩))

private theorem unary_redundant (i : Fin g) (w : Wire (Address n) g)
    (hw : available i.val w) (f : Bool → Bool)
    (hf : ∀ x, run c x g i = f (read x (run c x g) w)) : Redundant c i := by
  by_cases h : f false = f true
  · refine ⟨.inr (.inr ()),trivial,f false,fun x => ?_⟩
    rw [hf]
    cases read x (run c x g) w <;> simp [read,h]
  refine ⟨w,hw,f false,fun x => ?_⟩
  rw [hf]
  have e := Bool.eq_not_of_ne (Ne.symm h)
  cases read x (run c x g) w <;> simp [e]

structure Corners (c : Decision n g) where
  left : Fin g → Bool
  right : Fin g → Bool
  rule : ∀ i ∈ corners c, cornerOp (c.1 i).2.2 (left i) (right i)

theorem corner_exists (hc : Optimal n c) : Nonempty (Corners c) := by
  have aux (i : Fin g) : ∃ a b, i ∈ corners c → cornerOp (c.1 i).2.2 a b := by
    by_cases hi : i ∈ corners c
    · rcases classify (c.1 i).2.2 with hp|⟨a,b,h⟩|⟨f,h⟩|⟨f,h⟩
      · exact ((mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hp⟩)).elim
      · exact ⟨a,b,fun _ => h⟩
      · exact (no_redundancy hc i (unary_redundant i _ (hc.1.1 i).1 f
          (fun x => by rw [gate_eval hc.1.1,h]))).elim
      · exact (no_redundancy hc i (unary_redundant i _ (hc.1.1 i).2 f
          (fun x => by rw [gate_eval hc.1.1,h]))).elim
    exact ⟨false,false,fun h => (hi h).elim⟩
  choose a b h using aux
  exact ⟨⟨a,b,h⟩⟩

abbrev Site (n g : ℕ) := Wire (Address n) g
def node (i : Fin g) : Site n g := .inr (.inl i)
def portWire (c : Decision n g) : Port c → Site n g
  | .inl i => node i.val
  | .inr a => .inl a.val

theorem port_injective (c : Decision n g) : Function.Injective (portWire c) := by
  rintro (i|a) (j|b) he <;> simp [portWire,node] at he ⊢ <;> exact Subtype.ext he

def onInput (c : Decision n g) (x : Table n) (w : Site n g) := read x (run c x g) w

theorem port_value (c : Decision n g) (x : Table n) (i : Port c) :
    onInput c x (portWire c i) = values c x i := by cases i <;> rfl

def parents (c : Decision n g) (i : Fin g) : Finset (Site n g) :=
  {(c.1 i).1,(c.1 i).2.1}

theorem parent_card (c : Decision n g) (i : Fin g) : (parents c i).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

def misses (K : Corners c) (x : Table n) (i : Fin g) : Prop :=
  onInput c x (c.1 i).1 ≠ K.left i ∨ onInput c x (c.1 i).2.1 ≠ K.right i

def failed (K : Corners c) (x : Table n) := (corners c).filter (misses K x)
def single (K : Corners c) (x : Table n) (i : Fin g) : Site n g :=
  if onInput c x (c.1 i).1 = K.left i then (c.1 i).2.1 else (c.1 i).1

def needs (K : Corners c) (x : Table n) (i : Fin g) : Finset (Site n g) :=
  if i ∈ failed K x then {single K x i} else parents c i

theorem needs_parents (K : Corners c) (x : Table n) (i : Fin g) :
    needs K x i ⊆ parents c i := by
  unfold needs
  split
  · simp only [singleton_subset_iff, single, parents]
    split <;> simp
  · rfl

theorem force_gate (hc : Ordered c) (K : Corners c) (x : Table n) (y : Site n g → Bool) (i : Fin g)
    (he : ∀ w ∈ needs K x i, y w = onInput c x w) :
    (c.1 i).2.2 (y (c.1 i).1) (y (c.1 i).2.1) = run c x g i := by
  rw [gate_eval hc]
  change (c.1 i).2.2 (y _) (y _) =
    (c.1 i).2.2 (onInput c x _) (onInput c x _)
  by_cases h : i ∈ failed K x
  · have hh := mem_filter.mp h
    have eq := he (single K x i) (by simp [needs,h])
    rw [K.rule i hh.1, K.rule i hh.1 (onInput c x _)]
    by_cases hl : onInput c x (c.1 i).1 = K.left i
    · have hr := Or.resolve_left hh.2 (not_not.mpr hl)
      rw [single,if_pos hl] at eq
      simp [eq,hr]
    · rw [single,if_neg hl] at eq
      simp [eq,hl]
  · rw [he _ (by simp [needs,parents,h]),he _ (by simp [needs,parents,h])]

end
end MCSP613
