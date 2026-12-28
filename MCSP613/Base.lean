import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Order.LiminfLimsup

/-!
MCSP at generator budget n. A circuit of capacity g is a topologically
ordered array with g slots. Unused slots are permitted. One wire can be
read arbitrarily often. Sign changes on gate inputs are absorbed into
the arbitrary two-bit truth table. An output sign is explicit.
-/

namespace MCSP613
noncomputable section

abbrev Address (n : ℕ) := Fin n → Bool
abbrev Table (n : ℕ) := Address n → Bool
def size (n : ℕ) := 2 ^ n
def desc (n : ℕ) := 1 + (n + 1) * (4 + 2 * Nat.clog 2 (2*n + 2))

abbrev Wire (α : Type) (g : ℕ) := α ⊕ (Fin g ⊕ Unit)
abbrev Op := Bool → Bool → Bool
abbrev Gate (α : Type) (g : ℕ) := Wire α g × Wire α g × Op
abbrev Net (α : Type) (g : ℕ) := (Fin g → Gate α g) × Wire α g × Bool
variable {α : Type} {g : ℕ}

def available (i : ℕ) : Wire α g → Prop
  | .inr (.inl j) => j.val < i
  | _ => True

def Ordered (c : Net α g) : Prop :=
  ∀ i, available i.val (c.1 i).1 ∧ available i.val (c.1 i).2.1

def read (x : α → Bool) (z : Fin g → Bool) : Wire α g → Bool
  | .inl a => x a
  | .inr (.inl j) => z j
  | .inr (.inr _) => false

/-- Unroll the circuit synchronously for k steps. With ordered wires,
gate i has reached its final value by time i+1. -/
def run (c : Net α g) (x : α → Bool) : ℕ → Fin g → Bool
  | 0 => fun _ => false
  | k+1 => fun i =>
    let v := c.1 i
    let w := read x (run c x k)
    v.2.2 (w v.1) (w v.2.1)

def eval (c : Net α g) (x : α → Bool) : Bool :=
  xor (read x (run c x g) c.2.1) c.2.2

theorem run_stable {c : Net α g} (hc : Ordered c) (x : α → Bool) (k : ℕ)
    (i : Fin g) (hi : i.val < k) : run c x (k+1) i = run c x k i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have step (w : Wire α g) (hw : available i.val w) :
        read x (run c x (k+1)) w = read x (run c x k) w := by
      rcases w with a | (j | u)
      · rfl
      · exact ih j (by change j.val < i.val at hw; omega)
      · rfl
    change (c.1 i).2.2 _ _ = (c.1 i).2.2 _ _
    rw [step _ (hc i).1, step _ (hc i).2]

def Yes (n : ℕ) (t : Table n) : Prop :=
  ∃ c : Net (Fin n) n, Ordered c ∧ eval c = t

def Decides (n : ℕ) (c : Net (Address n) g) : Prop :=
  Ordered c ∧ ∀ t, eval c t = true ↔ Yes n t

/-- No depth, uniformity, or fan-out condition on competitors. -/
def Optimal (n : ℕ) (c : Net (Address n) g) : Prop :=
  Decides n c ∧ ∀ {k : ℕ} (d : Net (Address n) k), Decides n d → g ≤ k

theorem address_card (n : ℕ) : Fintype.card (Address n) = size n := by
  simp [Address, size, Fintype.card_fun]

theorem descriptions (n : ℕ) :
    Fintype.card (Net (Fin n) n) ≤ 2 ^ desc n := by
  let k := Nat.clog 2 (2*n + 2)
  have w : Fintype.card (Wire (Fin n) n) ≤ 2^k := by
    simp only [Wire, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    exact le_trans (by omega : n + (n + 1) ≤ 2*n + 2) (Nat.le_pow_clog (by decide : 1 < 2) _)
  have op : Fintype.card Op = 16 := by simp [Op, Fintype.card_fun]
  have gate : Fintype.card (Gate (Fin n) n) ≤ 2 ^ (4 + 2*k) := by
    rw [show Fintype.card (Gate (Fin n) n) = _ from Fintype.card_prod _ _,
      Fintype.card_prod, op]
    refine le_trans (Nat.mul_le_mul w (Nat.mul_le_mul_right 16 w)) ?_
    rw [pow_add, mul_comm 2 k, pow_mul]; exact le_of_eq (by ring)
  change Fintype.card ((Fin n → Gate (Fin n) n) × Wire (Fin n) n × Bool) ≤ _
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod (Wire (Fin n) n) Bool,
    Fintype.card_bool]
  refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left gate n) (Nat.mul_le_mul_right 2 w)) ?_
  rw [← pow_mul, show 2 ^ k * 2 = 2 ^ (k+1) from (pow_succ _ _).symm, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change (4+2*k)*n + (k+1) ≤ 1 + (n+1)*(4+2*k)
  nlinarith

open Classical in
theorem yes_bound (n : ℕ) : (Finset.univ.filter (Yes n)).card ≤ 2 ^ desc n := by
  let all := (Finset.univ : Finset (Net (Fin n) n)).image eval
  have sub : Finset.univ.filter (Yes n) ⊆ all := by
    intro t ht
    obtain ⟨c, _, eq⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, eq⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans
    (by rw [Finset.card_univ]; exact descriptions n))

end
end MCSP613
