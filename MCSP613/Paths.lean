import MCSP613.Support

/-! Private paths, stopping wires and propagation of raw changes. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {u v w d : Site n g} {i j : Fin g}

def level : Site n g → ℕ
  | .inr (.inl k) => k.val + 1
  | _ => 0

theorem parent_lower (hc : Ordered c) (hw : w ∈ parents c i) :
    level w < level (node (n := n) i) := by
  rcases w with a | (j|z)
  · simp [node,level]
  · exact Nat.succ_lt_succ (gate_before hc hw)
  · simp [node,level]

structure Sole (c : Decision n g) (w : Site n g) (i : Fin g) : Prop where
  pin : w ∈ parents c i
  internal : w ≠ c.2.1
  uniq : ∀ j, w ∈ parents c j → j = i

inductive Walk (c : Decision n g) : Site n g → Site n g → Prop
  | stay (w) : Walk c w w
  | step {w i d} : Sole c w i → Walk c (node i) d → Walk c w d

theorem Walk.join (h : Walk c u v) (k : Walk c v w) : Walk c u w := by
  induction h with
  | stay => exact k
  | step a _ ih => exact .step a (ih k)

theorem Walk.le (h : Walk c u v) (hc : Ordered c) : level u ≤ level v := by
  induction h with
  | stay => exact le_rfl
  | step a _ ih => exact (parent_lower hc a.pin).le.trans ih

theorem Walk.last (h : Walk c u v) :
    u = v ∨ ∃ i w, v = node i ∧ Walk c u w ∧ Sole c w i := by
  induction h with
  | stay => exact Or.inl rfl
  | @step x i y a _ ih =>
    rcases ih with h | ⟨j,w,rfl,p,b⟩
    · exact Or.inr ⟨i,x,h.symm,.stay _,a⟩
    · exact Or.inr ⟨j,w,rfl,.step a p,b⟩

theorem Walk.compare (h : Walk c u v) (k : Walk c u w) : Walk c v w ∨ Walk c w v := by
  induction h with
  | stay => exact Or.inl k
  | @step x i y a t ih =>
    cases k with
    | stay => exact Or.inr (.step a t)
    | @step _ j _ b t =>
      have e := a.uniq _ b.pin
      subst j
      exact ih t

theorem Walk.at_pin (hc : Ordered c) (h : Walk c u v) (a : Sole c u i)
    (b : v ∈ parents c i) : u = v := by
  cases h with
  | stay => rfl
  | step e t =>
    have lt := parent_lower hc b
    have le := t.le hc
    rw [a.uniq _ e.pin] at le
    exact (not_le.mpr lt le).elim

theorem Walk.unique_pin (hc : Ordered c) (p : Walk c w u) (q : Walk c w v)
    (a : Sole c u i) (b : Sole c v i) : u = v := by
  rcases p.compare q with h|h
  · exact h.at_pin hc a b.pin
  · exact (h.at_pin hc b a.pin).symm

def Stop (c : Decision n g) (w : Site n g) := w = c.2.1 ∨ 2 ≤ degree c w

theorem Sole.not_stop (a : Sole c w i) : ¬Stop c w := by
  have h : consumers c w ⊆ {i} := fun j hj =>
    mem_singleton.mpr (a.uniq _ (mem_filter.mp hj).2)
  have h' := card_le_card h
  rw [card_singleton] at h'
  simp [Stop,degree,a.internal]; omega

theorem Walk.stop (h : Walk c u v) (a : Stop c u) : u = v := by
  cases h with
  | stay => rfl
  | step e _ => exact (e.not_stop a).elim

theorem sole_of_nonstop (h : ¬Stop c w) (a : w ∈ parents c i) : Sole c w i := by
  have ho : w ≠ c.2.1 := fun he => h (Or.inl he)
  have h1 : degree c w < 2 := lt_of_not_ge (fun he => h (Or.inr he))
  simp only [degree,if_neg ho,add_zero] at h1
  have le : (consumers c w).card ≤ 1 := by omega
  exact ⟨a,ho,fun j hj => card_le_one.mp le j
    (mem_filter.mpr ⟨mem_univ _,hj⟩) i (mem_filter.mpr ⟨mem_univ _,a⟩)⟩

theorem find_stop (hc : Ordered c) (w : Site n g) :
    ∃ d, Walk c w d ∧ (Stop c d ∨ degree c d = 0) := by
  suffices ∀ k, ∀ v : Site n g, g < level v + k →
      ∃ d, Walk c v d ∧ (Stop c d ∨ degree c d = 0)
    from this (g+1) w (by omega)
  intro k
  induction k with
  | zero =>
    intro v hv
    have le : level v ≤ g := by
      rcases v with a|(i|o) <;> simp [level]; omega
    omega
  | succ k ih =>
    intro v hv
    by_cases hs : Stop c v
    · exact ⟨v,.stay _,Or.inl hs⟩
    by_cases he : (consumers c v).Nonempty
    · obtain ⟨i,hi⟩ := he
      have a := sole_of_nonstop hs (mem_filter.mp hi).2
      have lt := parent_lower hc a.pin
      obtain ⟨d,p,r⟩ := ih (node i) (by omega)
      exact ⟨d,.step a p,r⟩
    have ho : v ≠ c.2.1 := fun e => hs (Or.inl e)
    exact ⟨v,.stay _,Or.inr (by simp [degree,ho,not_nonempty_iff_eq_empty.mp he])⟩

theorem raw_active {s : Finset (Address n)} {a : Address n} (h : a ∉ s)
    (p : Walk c (.inl a) d) : d ∈ active s g := by
  rcases p.last with rfl|⟨i,w,rfl,_,_⟩
  · exact mem_union_left _ (mem_image_of_mem _ (mem_compl.mpr h))
  · exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))

theorem node_eval (hc : Ordered c) (t : Table n) (i : Fin g) :
    onInput c t (node i) = (c.1 i).2.2 (onInput c t (c.1 i).1)
      (onInput c t (c.1 i).2.1) := gate_eval hc t i

theorem changed_parent (hc : Ordered c) {t r : Table n}
    (he : onInput c t (node i) ≠ onInput c r (node i)) :
    ∃ a ∈ parents c i, onInput c t a ≠ onInput c r a := by
  by_contra! h
  apply he
  rw [node_eval hc,node_eval hc,h _ (by simp [parents]),h _ (by simp [parents])]

/-- A change either travels privately up to its designated wire or has
already changed that wire at an earlier gate. -/
theorem change_trace (hc : Ordered c) {t r : Table n} (f : Address n → Site n g)
    (h : ∀ a, t a ≠ r a → Walk c (.inl a) (f a))
    (w : Site n g) (hw : onInput c t w ≠ onInput c r w) :
    ∃ a, t a ≠ r a ∧ ((Walk c (.inl a) w ∧ Walk c w (f a)) ∨
      (level (f a) < level w ∧ onInput c t (f a) ≠ onInput c r (f a))) := by
  induction w using (measure (level (n := n) (g := g))).wf.induction with
  | h w ih =>
    rcases w with x|(j|z)
    · exact ⟨x,hw,Or.inl ⟨.stay _,h x hw⟩⟩
    · obtain ⟨u,hu,he⟩ := changed_parent hc (i := j) hw
      have lt := parent_lower hc hu
      obtain ⟨a,ha,hh⟩ := ih u lt he
      refine ⟨a,ha,?_⟩
      rcases hh with ⟨p,q⟩|⟨hl,hh⟩
      · by_cases eq : u = f a
        · subst u; exact Or.inr ⟨lt,he⟩
        have aux {z} (hq : Walk c u z) (hne : u ≠ z) : Sole c u j ∧ Walk c (node j) z := by
          cases hq with
          | stay => exact (hne rfl).elim
          | step e t => rw [e.uniq _ hu]; exact ⟨e,t⟩
        obtain ⟨e,s⟩ := aux q eq
        exact Or.inl ⟨p.join (.step e (.stay _)),s⟩
      · exact Or.inr ⟨hl.trans lt,hh⟩
    · exact (hw rfl).elim

theorem cut_output (hc : Ordered c) {t r : Table n}
    (h : ∀ a, t a ≠ r a → Walk c (.inl a) d)
    (he : onInput c t d = onInput c r d) : eval c t = eval c r := by
  suffices onInput c t c.2.1 = onInput c r c.2.1 from congrArg (fun b => xor b c.2.2) this
  by_contra ne
  obtain ⟨_,_,hh⟩ := change_trace hc (fun _ => d) h _ ne
  rcases hh with ⟨_,p⟩|⟨_,hh⟩
  · exact ne ((p.stop (Or.inl rfl)).symm ▸ he)
  · exact hh he

end
end MCSP613
