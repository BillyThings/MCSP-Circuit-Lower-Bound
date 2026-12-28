import MCSP613.Affine

/-! Counting gates on the actual ordered network and charging every
raw XOR with a common supplier as a single group. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical

variable {n g : ℕ}
abbrev Decision (n g : ℕ) := Net (Address n) g

def parityGate (op : Op) := ∃ b, ∀ x y, op x y = xor (xor x y) b

def touches (c : Decision n g) (i : Fin g) (a : Address n) :=
  (c.1 i).1 = .inl a ∨ (c.1 i).2.1 = .inl a

def allXor (c : Decision n g) := univ.filter (fun i => parityGate (c.1 i).2.2)
def corners (c : Decision n g) := univ \ allXor c
def rawXor (c : Decision n g) := (allXor c).filter (fun i => ∃ a, touches c i a)
def innerXor (c : Decision n g) := allXor c \ rawXor c
def direct (c : Decision n g) :=
  univ.filter (fun a => ∃ i ∈ corners c, touches c i a)
def signal (c : Decision n g) (i : Fin g) (s : Sample n) := run c (probe s) g i

def M (c : Decision n g) := (rawXor c).card
def F (c : Decision n g) := (innerXor c).card
def L (c : Decision n g) := (corners c).card
def p (c : Decision n g) := (direct c).card

theorem gate_count (c : Decision n g) : g = M c + F c + L c := by
  have h1 := card_sdiff_add_card_eq_card (show rawXor c ⊆ allXor c from filter_subset _ _)
  have h2 := card_sdiff_add_card_eq_card (subset_univ (allXor c))
  rw [card_univ, Fintype.card_fin] at h2
  unfold M F L innerXor corners
  omega

theorem gate_eval {α : Type} {c : Net α g} (hc : Ordered c) (x : α → Bool) (i : Fin g) :
    run c x g i = (c.1 i).2.2 (read x (run c x g) (c.1 i).1)
      (read x (run c x g) (c.1 i).2.1) :=
  (run_stable hc x g i i.isLt).symm

theorem variation_sign {Ω : Type} [Fintype Ω] (h : Ω → Bool) (b : Bool) :
    variation (fun w => xor (h w) b) = variation h := by
  have he : (fun w => signBit (xor (h w) b)) =
      (fun w => signBit b * signBit (h w)) := funext fun _ => by rw [sign_xor,mul_comm]
  unfold variation
  rw [he, avg_mul, mul_pow, sign_sq, one_mul]

/-- A wire either comes from a gate or is an original entry. -/
def partner (a : Address n) (j : Address n ⊕ Fin g) :
    Wire (Address n) g × Wire (Address n) g :=
  (.inl a, match j with
    | .inl x => .inl x
    | .inr k => .inr (.inl k))

/-- These are local wiring conditions, with no numerical lower bound.
A raw XOR has two distinct nonconstant inputs. Equal XORs up to signs
have been merged, including when their two inputs occur in reverse order. -/
structure Layout (c : Decision n g) where
  raw : Fin g → Address n
  other : Fin g → Address n ⊕ Fin g
  pins : ∀ i ∈ rawXor c,
    ((c.1 i).1,(c.1 i).2.1) = partner (raw i) (other i) ∨
    ((c.1 i).2.1,(c.1 i).1) = partner (raw i) (other i)
  distinct : ∀ i ∈ rawXor c, other i ≠ .inl (raw i)
  unique : ∀ i ∈ rawXor c, ∀ j ∈ rawXor c, other i = other j → raw i = raw j → i = j

def X (c : Decision n g) := ∑ i ∈ rawXor c, variation (signal c i)
def W (c : Decision n g) := ∑ i ∈ corners c, variation (signal c i)
def J (c : Decision n g) := X c + (p c : ℝ) / 2

def supply (c : Decision n g) (w : Address n ⊕ Fin g) (s : Sample n) : Bool :=
  match w with
  | .inl x => probe s x
  | .inr j => signal c j s

theorem raw_formula {c : Decision n g} (hc : Ordered c) (v : Layout c)
    (i : Fin g) (hi : i ∈ rawXor c) :
    variation (signal c i) =
    variation (fun w => xor (probe w (v.raw i)) (supply c (v.other i) w)) := by
  obtain ⟨b,hb⟩ := (mem_filter.mp ((mem_filter.mp hi).1 : i ∈ allXor c)).2
  have he : signal c i =
      fun w => xor (xor (probe w (v.raw i)) (supply c (v.other i) w)) b := by
    funext w
    unfold signal
    rw [gate_eval hc, hb]
    rcases v.pins i hi with e | e
    · have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      dsimp only at e1 e2
      rw [e1, e2]
      cases hh : v.other i <;> rfl
    · have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      dsimp only at e1 e2
      rw [e2, e1, Bool.xor_comm
        (read (probe w) _ _) (read (probe w) _ _)]
      cases hh : v.other i <;> rfl
  rw [he]
  exact variation_sign _ _

theorem grouped_saving {c : Decision n g} (hc : Ordered c) (v : Layout c) :
    (M c:ℝ)/2 ≤ X c + (X c + W c + (F c : ℝ)/2) := by
  let credit i := 1/2 - variation (signal c i)
  let charge : Address n ⊕ Fin g → ℝ := Sum.elim (fun _ => 0)
    (fun j => variation (signal c j))
  have group (j : Address n ⊕ Fin g) :
      (∑ i ∈ (rawXor c).filter (fun i => v.other i = j), credit i) ≤ charge j := by
    let a := (rawXor c).filter (fun i => v.other i = j)
    cases j with
    | inl y =>
      apply le_of_eq
      change _ = 0
      apply sum_eq_zero
      intro i hi
      obtain ⟨hr,he⟩ := mem_filter.mp hi
      have ne : v.raw i ≠ y := fun eq => v.distinct i hr (by rw [he,eq])
      unfold credit
      rw [raw_formula hc v i hr, he]
      change 1/2 - variation (fun w => xor (probe w (v.raw i)) (probe w y)) = 0
      rw [pair_variation _ _ ne, sub_self]
    | inr j =>
      refine le_trans (le_of_eq ?_) (affine_saving (a.image v.raw) (signal c j))
      apply sum_bij (fun i _ => v.raw i)
      · exact fun i hi => mem_image_of_mem _ hi
      · intro i hi k hk eq
        exact v.unique i (mem_filter.mp hi).1 k (mem_filter.mp hk).1
          ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm) eq
      · intro x hx
        obtain ⟨i,hi,eq⟩ := mem_image.mp hx
        exact ⟨i,hi,eq⟩
      · intro i hi
        obtain ⟨hr,he⟩ := mem_filter.mp hi
        unfold credit
        rw [raw_formula hc v i hr, he]
        rfl
  have sum := sum_le_sum (s := univ) (fun j _ => group j)
  rw [sum_fiberwise, Fintype.sum_sum_type] at sum
  simp only [charge, Sum.elim_inl, Sum.elim_inr, sum_const_zero, zero_add] at sum
  have hf := sum_le_card_nsmul (innerXor c) (fun i => variation (signal c i))
    (1/2) (fun i _ => variation_le _)
  rw [nsmul_eq_mul] at hf
  have split1 := sum_sdiff (subset_univ (allXor c)) (f := fun i => variation (signal c i))
  have split2 := sum_sdiff (show rawXor c ⊆ allXor c from filter_subset _ _)
    (f := fun i => variation (signal c i))
  rw [← split1, ← split2] at sum
  simp only [credit, sum_sub_distrib, sum_const, nsmul_eq_mul] at sum
  unfold M X W F corners innerXor
  unfold innerXor at hf
  linarith

end
end MCSP613
