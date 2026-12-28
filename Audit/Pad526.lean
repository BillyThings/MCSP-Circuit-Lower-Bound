import MCSP613.Base

/-! Gate equations, synchronous evaluation and exact versus at-most budgets.
The proofs work for every input type, including the empty type. -/
namespace Pad526
open MCSP613

variable {α : Type} {k m : ℕ} {c : Net α k}

/-- The simultaneous truth-table equations for one input. -/
def Solves (c : Net α k) (x : α → Bool) (z : Fin k → Bool) : Prop :=
  ∀ i, z i = (c.1 i).2.2 (MCSP613.read x z (c.1 i).1) (MCSP613.read x z (c.1 i).2.1)

theorem earlier (x : α → Bool) {a b : Fin k → Bool} {t : ℕ}
    (eq : ∀ j : Fin k, j.val < t → a j = b j)
    (w : Wire α k) (hw : available t w) :
    MCSP613.read x a w = MCSP613.read x b w := by
  rcases w with i | (j | u)
  · rfl
  · exact eq j hw
  · rfl

/-- At both times the gate has seen its entire dependency cone. -/
theorem settled (hc : Ordered c) (x : α → Bool) (s t : ℕ)
    (i : Fin k) (hs : i.val < s) (ht : i.val < t) :
    run c x s i = run c x t i := by
  induction s generalizing i t with
  | zero => omega
  | succ s ih =>
    cases t with
    | zero => omega
    | succ t =>
      have e (j : Fin k) (h : j.val < i.val) : run c x s j = run c x t j :=
        ih t j (by omega) (by omega)
      change (c.1 i).2.2 _ _ = (c.1 i).2.2 _ _
      rw [earlier x e _ (hc i).1, earlier x e _ (hc i).2]

theorem solve_iff (hc : Ordered c) (x : α → Bool) (z : Fin k → Bool) :
    Solves c x z ↔ z = run c x k := by
  constructor
  · intro hz
    suffices ∀ t : ℕ, ∀ i : Fin k, i.val < t → z i = run c x t i from
      funext fun i => this k i i.isLt
    intro t
    induction t with
    | zero => intro i hi; omega
    | succ t ih =>
      intro i hi
      have e (j : Fin k) (h : j.val < i.val) : z j = run c x t j :=
        ih j (by omega)
      rw [hz i,earlier x e _ (hc i).1,earlier x e _ (hc i).2]
      rfl
  · rintro rfl i
    exact settled hc x k (k+1) i i.isLt (by omega)

theorem unique_solution (hc : Ordered c) (x : α → Bool) :
    ∃! z, Solves c x z := by
  exact ⟨_, (solve_iff hc x _).mpr rfl, fun z hz => (solve_iff hc x z).mp hz⟩

theorem eval_iff (hc : Ordered c) (x : α → Bool) (b : Bool) :
    eval c x = b ↔ ∃ z, Solves c x z ∧ xor (MCSP613.read x z c.2.1) c.2.2 = b := by
  constructor
  · intro eq
    exact ⟨_, (solve_iff hc x _).mpr rfl,eq⟩
  · rintro ⟨z,hz,eq⟩
    rw [(solve_iff hc x z).mp hz] at eq
    exact eq

def extend (le : k ≤ m) : Wire α k → Wire α m
  | .inl a => .inl a
  | .inr (.inl i) => .inr (.inl (Fin.castLE le i))
  | .inr (.inr u) => .inr (.inr u)

theorem earlier_extend (le : k ≤ m) (t : ℕ) (w : Wire α k) :
    available t (extend le w) ↔ available t w := by
  rcases w with a | (j | u) <;> rfl

theorem read_extend (le : k ≤ m) (x : α → Bool) (z : Fin m → Bool) (w : Wire α k) :
    MCSP613.read x z (extend le w) = MCSP613.read x (fun i => z (Fin.castLE le i)) w := by
  rcases w with a | (j | u) <;> rfl

/-- Preserve the first k gates and the original output. Every extra slot
computes false from two constant wires. -/
def pad (le : k ≤ m) (c : Net α k) : Net α m :=
  (fun i =>
    if hi : i.val < k then
      let v := c.1 ⟨i.val,hi⟩
      (extend le v.1,extend le v.2.1,v.2.2)
    else (.inr (.inr ()),.inr (.inr ()),fun _ _ => false),
    extend le c.2.1,c.2.2)

theorem pad_ordered (le : k ≤ m) (hc : Ordered c) : Ordered (pad le c) := by
  intro i
  by_cases hi : i.val < k
  · simp only [pad,dif_pos hi,earlier_extend]
    exact hc ⟨i.val,hi⟩
  · simp only [pad,dif_neg hi]
    exact ⟨trivial,trivial⟩

theorem restrict (le : k ≤ m) (x : α → Bool) (z : Fin m → Bool)
    (hz : Solves (pad le c) x z) :
    Solves c x (fun i => z (Fin.castLE le i)) := by
  intro i
  have h := hz (Fin.castLE le i)
  have hi : (Fin.castLE le i).val < k := i.isLt
  simp only [pad,dif_pos hi,read_extend] at h
  exact h

theorem pad_eval (le : k ≤ m) (hc : Ordered c) : eval (pad le c) = eval c := by
  funext x
  let z := run (pad le c) x m
  have hz : Solves (pad le c) x z := (solve_iff (pad_ordered le hc) x z).mpr rfl
  have eq := (solve_iff hc x _).mp (restrict le x z hz)
  change xor (MCSP613.read x z (extend le c.2.1)) c.2.2 = _
  rw [read_extend,eq]
  rfl

theorem yes_iff (n : ℕ) (t : Table n) :
    Yes n t ↔ ∃ k ≤ n, ∃ c : Net (Fin n) k, Ordered c ∧ eval c = t := by
  constructor
  · intro h
    exact ⟨n,le_rfl,h⟩
  · rintro ⟨k,hk,d,hd,eq⟩
    exact ⟨pad hk d,pad_ordered hk hd,(pad_eval hk hd).trans eq⟩

end Pad526
#check Pad526.yes_iff
#print axioms Pad526.yes_iff
