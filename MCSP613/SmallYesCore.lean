import MCSP613.Support

/-! Small positive supports use a Boolean core, followed by one AND
with a signed literal for each common coordinate. -/
namespace MCSP613.SmallYes
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ}

abbrev Gen (n : ℕ) := Net (Fin n) n

def Built (k : ℕ) (P : Address n → Prop) : Prop :=
  ∃ c : Gen n, Ordered c ∧ available k c.2.1 ∧
    ∀ z, eval c z = true ↔ P z

theorem built_true : Built 0 (fun _ : Address n => True) := by
  let z : Wire (Fin n) n := .inr (.inr ())
  let c : Gen n := (fun _ => (z,z,fun _ _ => false),z,true)
  exact ⟨c,fun _ => ⟨trivial,trivial⟩,trivial,fun _ => iff_of_true rfl trivial⟩

private theorem prefix_kept {c d : Gen n} (hc : Ordered c) (hd : Ordered d)
    (k : ℕ) (he : ∀ i : Fin n, i.val < k → c.1 i = d.1 i)
    (z : Address n) (w : Wire (Fin n) n) (hw : available k w) :
    read z (run d z n) w = read z (run c z n) w := by
  induction k generalizing w with
  | zero =>
    rcases w with _|(j|_)
    · rfl
    · exact (Nat.not_lt_zero _ hw).elim
    · rfl
  | succ k ih =>
    rcases w with _|(j|_)
    · rfl
    · change j.val < k+1 at hw
      change run d z n j = run c z n j
      rw [gate_eval hd,gate_eval hc,← he j hw]
      have lift (u : Wire (Fin n) n) (hu : available j.val u) : available k u := by
        rcases u with _|(l|_)
        · trivial
        · exact lt_of_lt_of_le (show l.val < j.val from hu) (Nat.le_of_lt_succ hw)
        · trivial
      have step := ih (fun i hi => he i (Nat.lt_succ_of_lt hi))
      rw [step _ (lift _ (hc j).1),step _ (lift _ (hc j).2)]
    · rfl

theorem literal {k : ℕ} {P : Address n → Prop} (h : Built k P)
    (hk : k < n) (i : Fin n) (b : Bool) :
    Built (k+1) (fun z => P z ∧ z i = b) := by
  obtain ⟨c,hc,ha,he⟩ := h
  let j : Fin n := ⟨k,hk⟩
  let op : Op := fun u v => xor u c.2.2 && decide (v = b)
  let gate : Gate (Fin n) n := (c.2.1,.inl i,op)
  let d : Gen n := (fun l => if l = j then gate else c.1 l,.inr (.inl j),false)
  have hd : Ordered d := by
    intro l
    change available l.val (if l = j then gate else c.1 l).1 ∧
      available l.val (if l = j then gate else c.1 l).2.1
    split
    · subst l; exact ⟨ha,trivial⟩
    · exact hc l
  refine ⟨d,hd,Nat.lt_succ_self k,?_⟩
  intro z
  have prev := prefix_kept hc hd k (by
    intro l hl
    have ne : l ≠ j := (show l < j from hl).ne
    simp [d,ne]) z _ ha
  have ge : d.1 j = gate := by simp [d]
  change xor (run d z n j) false = true ↔ _
  rw [Bool.xor_false,gate_eval hd,ge]
  change (xor (read z (run d z n) c.2.1) c.2.2 && decide (z i = b)) = true ↔ _
  rw [prev,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_left' (he z)

theorem extend {k : ℕ} {P : Address n → Prop} (h : Built k P)
    (x : Address n) (s : Finset (Fin n)) (hk : k + s.card ≤ n) :
    Built (k + s.card) (fun z => P z ∧ ∀ i ∈ s, z i = x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    rw [card_insert_of_not_mem hi] at hk ⊢
    have hl := literal (ih (by omega)) (by omega) i (x i)
    have hp : (fun z => P z ∧ ∀ j ∈ insert i s, z j = x j) =
        (fun z => (P z ∧ ∀ j ∈ s, z j = x j) ∧ z i = x i) := by
      funext z; simp [and_assoc,and_left_comm,and_comm]
    rw [hp]
    exact hl

theorem finish {k : ℕ} {P : Address n → Prop} (h : Built k P)
    (x : Address n) (s : Finset (Fin n)) (hk : k ≤ s.card)
    (t : Table n) (ht : ∀ z, (P z ∧ ∀ i ∉ s, z i = x i) ↔ t z = true) :
    Yes n t := by
  have hh := card_compl_add_card s
  rw [Fintype.card_fin] at hh
  obtain ⟨c,hc,_,he⟩ := extend h x sᶜ (by omega)
  refine ⟨c,hc,?_⟩
  funext z
  apply Bool.eq_iff_iff.mpr
  rw [he,← ht]
  simp

theorem binary (h : 1 ≤ n) (i j : Fin n) (f : Op) :
    Built 1 (fun z : Address n => f (z i) (z j) = true) := by
  let l : Fin n := ⟨0,h⟩
  let c : Gen n := (fun _ => (.inl i,.inl j,f),.inr (.inl l),false)
  have hc : Ordered c := fun _ => ⟨trivial,trivial⟩
  refine ⟨c,hc,Nat.lt_succ_self 0,?_⟩
  intro z
  change xor (run c z n l) false = true ↔ _
  rw [Bool.xor_false,gate_eval hc]; rfl

theorem ternary (h : 3 ≤ n) (i j k : Fin n) (f g u : Op) :
    Built 3 (fun z : Address n => u (f (z i) (z j)) (g (z j) (z k)) = true) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let l : Fin n := ⟨2,h⟩
  let A : Gate (Fin n) n := (.inl i,.inl j,f)
  let B : Gate (Fin n) n := (.inl j,.inl k,g)
  let C : Gate (Fin n) n := (.inr (.inl a),.inr (.inl b),u)
  let c : Gen n := (fun m => if m = l then C else if m = b then B else A,
    .inr (.inl l),false)
  have hc : Ordered c := by
    intro m
    by_cases he : m = l
    · subst m
      simp only [c,if_pos]
      exact ⟨show 0 < 2 by decide,show 1 < 2 by decide⟩
    · by_cases hb : m = b
      · simp only [c,if_neg he,if_pos hb]; exact ⟨trivial,trivial⟩
      · simp only [c,if_neg he,if_neg hb]; exact ⟨trivial,trivial⟩
  have ea : c.1 a = A := by simp [c,a,l,b]
  have eb : c.1 b = B := by simp [c,b,l]
  have el : c.1 l = C := by simp [c]
  refine ⟨c,hc,Nat.lt_succ_self 2,?_⟩
  intro z
  change xor (run c z n l) false = true ↔ _
  rw [Bool.xor_false,gate_eval hc,el]
  change u (run c z n a) (run c z n b) = true ↔ _
  rw [gate_eval hc z a,gate_eval hc z b,ea,eb]
  rfl

end
end MCSP613.SmallYes
