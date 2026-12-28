import MCSP613

/-! Restrict, identify, permute or complement input positions. Every
gate keeps its index and every original internal wire keeps its value.
The two constants use the false wire with the appropriate polarity.
A complemented direct output is handled even for a zero-gate circuit. -/
namespace Pins526
noncomputable section
open MCSP613
variable {α β : Type} {g : ℕ}

def argument (r : α → β ⊕ Bool) (s : α → Bool) (x : β → Bool) : α → Bool :=
  fun a => xor (Sum.elim x id (r a)) (s a)

def pin (r : α → β ⊕ Bool) (s : α → Bool) : Wire α g → Wire β g × Bool
  | .inl a => match r a with
    | .inl b => (.inl b, s a)
    | .inr k => (.inr (.inr ()), xor k (s a))
  | .inr i => (.inr i, false)

def substNet (c : Net α g) (r : α → β ⊕ Bool) (s : α → Bool) : Net β g :=
  let f := pin (g := g) r s
  let change := fun (v : Gate α g) =>
    ((f v.1).1, (f v.2.1).1, fun a b =>
      v.2.2 (xor a (f v.1).2) (xor b (f v.2.1).2))
  (fun i => change (c.1 i), (f c.2.1).1, xor (f c.2.1).2 c.2.2)

theorem pin_order (r : α → β ⊕ Bool) (s : α → Bool) (i : ℕ) (w : Wire α g)
    (h : available i w) : available i (pin r s w).1 := by
  rcases w with a|u
  · cases hr : r a <;> simp only [pin,hr,available]
  · cases u <;> exact h

theorem subst_order (c : Net α g) (hc : Ordered c) (r : α → β ⊕ Bool) (s : α → Bool) :
    Ordered (substNet c r s) :=
  fun i => ⟨pin_order r s _ _ (hc i).1, pin_order r s _ _ (hc i).2⟩

theorem pin_read (r : α → β ⊕ Bool) (s : α → Bool) (x : β → Bool)
    (z : Fin g → Bool) (w : Wire α g) :
    xor (read x z (pin r s w).1) (pin r s w).2 =
      read (argument r s x) z w := by
  rcases w with a|(i|u)
  · cases hr : r a <;> simp [argument,pin,hr,MCSP613.read]
  · simp [pin,MCSP613.read]
  · rfl

theorem subst_run (c : Net α g) (r : α → β ⊕ Bool) (s : α → Bool)
    (x : β → Bool) (k : ℕ) :
    run (substNet c r s) x k = run c (argument r s x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    rw [run,run,ih]
    dsimp only [substNet]
    rw [pin_read, pin_read]

theorem subst_eval (c : Net α g) (r : α → β ⊕ Bool) (s : α → Bool) (x : β → Bool) :
    eval (substNet c r s) x = eval c (argument r s x) := by
  unfold eval
  rw [subst_run]
  dsimp only [substNet]
  rw [← Bool.xor_assoc,pin_read]

theorem signed (c : Net α g) (hc : Ordered c) (r : α → β ⊕ Bool) (s : α → Bool) :
    ∃ d : Net β g, Ordered d ∧ ∀ x, eval d x = eval c (argument r s x) :=
  ⟨substNet c r s, subst_order c hc r s, subst_eval c r s⟩

theorem rename (c : Net α g) (hc : Ordered c) (r : α → β ⊕ Bool) :
    ∃ d : Net β g, Ordered d ∧ ∀ x, eval d x = eval c (fun a => Sum.elim x id (r a)) := by
  obtain ⟨d,hd,he⟩ := signed c hc r (fun _ => false)
  refine ⟨d,hd,fun x => (he x).trans (congrArg (eval c) ?_)⟩
  funext a
  simp only [argument,Bool.xor_false]

theorem fix (c : Net (α ⊕ β) g) (hc : Ordered c) (b : β → Bool) :
    ∃ d : Net α g, Ordered d ∧ ∀ x, eval d x = eval c (Sum.elim x b) := by
  let r : α ⊕ β → α ⊕ Bool := Sum.elim Sum.inl (fun i => .inr (b i))
  obtain ⟨d,hd,he⟩ := rename c hc r
  refine ⟨d,hd,fun x => (he x).trans (congrArg (eval c) ?_)⟩
  funext i
  cases i <;> rfl

end
end Pins526
#check Pins526.fix
#check Pins526.rename
#print axioms Pins526.fix
