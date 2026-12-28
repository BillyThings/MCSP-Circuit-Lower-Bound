import MCSP613.Frontier

/-! Every Boolean function of finitely many inputs has an ordered
circuit. This ensures the exact minimum exists at every input length. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical

namespace Completeness
variable {α : Type} {g : ℕ}

private theorem later {a b : ℕ} {w : Wire α g} (h : available a w) (hab : a ≤ b) :
    available b w := by
  rcases w with _ | (i|_)
  · trivial
  · exact lt_of_lt_of_le (show i.val < a from h) hab
  · trivial

private theorem kept {c d : Net α g} (hc : Ordered c) (hd : Ordered d) (k : ℕ)
    (he : ∀ i : Fin g, i.val < k → c.1 i = d.1 i) (x : α → Bool)
    (w : Wire α g) (hw : available k w) :
    read x (run d x g) w = read x (run c x g) w := by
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
      change run d x g j = run c x g j
      rw [gate_eval hd,gate_eval hc,← he j hw]
      have step := ih (fun i hi => he i (Nat.lt_succ_of_lt hi))
      rw [step _ (later (hc j).1 (by omega)),step _ (later (hc j).2 (by omega))]
    · rfl

/-- The result wire can be built in some fixed number of slots after
any existing prefix, preserving every slot of that prefix. -/
private def Build (f : (α → Bool) → Bool) : Prop :=
  ∃ k, ∀ {g : ℕ} (s : ℕ), s + k ≤ g → ∀ c : Net α g, Ordered c →
    ∃ (d : Net α g) (w : Wire α g), Ordered d ∧ available (s+k) w ∧
      (∀ i : Fin g, i.val < s → c.1 i = d.1 i) ∧
      ∀ x, read x (run d x g) w = f x

private theorem zero : Build (fun _ : α → Bool => false) :=
  ⟨0,fun _ _ c hc => ⟨c,.inr (.inr ()),hc,trivial,fun _ _ => rfl,fun _ => rfl⟩⟩

private theorem raw (a : α) : Build (fun x : α → Bool => x a) :=
  ⟨0,fun _ _ c hc => ⟨c,.inl a,hc,trivial,fun _ _ => rfl,fun _ => rfl⟩⟩

private theorem join {f u : (α → Bool) → Bool} (op : Op) (hf : Build f) (hu : Build u) :
    Build (fun x => op (f x) (u x)) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hu
  refine ⟨k+l+1,?_⟩
  intro g s hs c hc
  obtain ⟨d,v,hd,hv,hcd,ef⟩ := hk s (by omega) c hc
  obtain ⟨e,w,he,hw,hde,eu⟩ := hl (s+k) (by omega) d hd
  let i : Fin g := ⟨s+k+l,by omega⟩
  let t : Net α g := (fun j => if j = i then (v,w,op) else e.1 j,e.2)
  have ht : Ordered t := by
    intro j
    dsimp only [t]
    split
    · subst j; exact ⟨later hv (Nat.le_add_right _ _),hw⟩
    · exact he j
  have het (j : Fin g) (hj : j.val < s+k+l) : e.1 j = t.1 j := by
    simp [t,(show j < i from hj).ne]
  refine ⟨t,.inr (.inl i),ht,show s+k+l < s+(k+l+1) by omega,?_,?_⟩
  · intro j hj
    exact (hcd j hj).trans ((hde j (by omega)).trans (het j (by omega)))
  · intro x
    have eq : t.1 i = (v,w,op) := by simp [t]
    change run t x g i = _
    rw [gate_eval ht,eq]
    change op (read x (run t x g) v) (read x (run t x g) w) = _
    rw [kept he ht _ het x v (later hv (by omega)),kept he ht _ het x w hw,
        kept hd he _ hde x v hv,ef,eu]

private theorem point [Fintype α] (y : α → Bool) :
    Build (fun x => decide (x = y)) := by
  have aux (s : Finset α) : Build (fun x : α → Bool => decide (∀ a ∈ s, x a = y a)) := by
    induction s using Finset.induction_on with
    | empty => simpa using join (fun _ _ => true) (zero (α := α)) zero
    | @insert a s _ ih =>
      have h := join (fun u v => decide (u = y a) && v) (raw a) ih
      simpa [forall_mem_insert] using h
  simpa [funext_iff] using aux univ

private theorem lookup [Fintype α] (s : Finset (α → Bool)) :
    Build (fun x => decide (x ∈ s)) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (α := α))
  | @insert y s _ ih =>
    simpa using join Bool.or (point y) ih

theorem complete [Fintype α] (P : (α → Bool) → Prop) :
    ∃ k, ∃ c : Net α k, Ordered c ∧ ∀ x, eval c x = true ↔ P x := by
  obtain ⟨k,h⟩ := lookup (univ.filter P)
  let z : Wire α k := .inr (.inr ())
  let empty : Net α k := (fun _ => (z,z,fun _ _ => false),z,false)
  obtain ⟨d,w,hd,_,_,he⟩ := h 0 (by simp : 0+k ≤ k) empty (fun _ => ⟨trivial,trivial⟩)
  let c : Net α k := (d.1,w,false)
  refine ⟨k,c,hd,?_⟩
  intro x
  have eq : run c x k = run d x k := by
    apply fixed_run (show Ordered c from hd)
    exact fun i => gate_eval hd x i
  change xor (read x (run c x k) w) false = true ↔ _
  rw [eq,Bool.xor_false,he]
  simp

end Completeness

theorem decision_exists (n : ℕ) : ∃ g, ∃ c : Decision n g, Decides n c :=
  Completeness.complete (Yes n)

def minG (n : ℕ) := Nat.find (decision_exists n)

theorem minG_spec (n : ℕ) : ∃ c : Decision n (minG n), Optimal n c := by
  obtain ⟨c,hc⟩ := Nat.find_spec (decision_exists n)
  exact ⟨c,hc,fun d hd => Nat.find_min' (decision_exists n) ⟨d,hd⟩⟩

end
end MCSP613
