import MCSP613.Compress

/-! Four local shapes from section 4.2. A forced gate is always kept in
its own triple. In the three-direct case we may choose it as the first
of the three. No fan-out restriction is imposed on the surrounding net. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

def exclusive (c : Decision n g) (h j : Fin g) :=
  node h ∈ parents c j ∧ InOnly c h j
where
  InOnly (d : Decision n g) (a b : Fin g) :=
    d.2.1 ≠ node a ∧ ∀ i, node a ∈ parents d i → i = b

def privateCase (c : Decision n g) (j : Fin g) (T : Finset (Fin g)) :=
  ∃ h w, T = {j,h,w} ∧ exclusive c h j ∧ node j ∈ parents c w

def ordinaryCase (c : Decision n g) (x : Address n) (j : Fin g) (T : Finset (Fin g)) :=
  ∃ a b, T = {j,a,b} ∧
    (Sum.inl x ∈ parents c a ∨ node j ∈ parents c a) ∧
    (Sum.inl x ∈ parents c b ∨ node j ∈ parents c b)

def pins (s : Finset (Address n)) (b : Bool) (t : Table n) := ∀ x ∈ s, t x = b

structure Candidates (c : Decision n g) where
  pool : Finset (Address n)
  subset : pool ⊆ direct c
  exceptions : (p c : ℝ) ≤ pool.card + 16 + 2 * (g - 2 * (size n : ℝ) + 4)
  first : Address n → Fin g
  bit : Address n → Bool
  triple : Address n → Finset (Fin g)
  three : ∀ x ∈ pool, (triple x).card = 3
  touch : ∀ x ∈ pool, Sum.inl x ∈ parents c (first x)
  force : ∀ x ∈ pool, Frozen c (fun t => t x = bit x) (first x)
  form : ∀ x ∈ pool, ordinaryCase c x (first x) (triple x) ∨
    privateCase c (first x) (triple x)

theorem first_mem (D : Candidates c) (x) (hx : x ∈ D.pool) : D.first x ∈ D.triple x := by
  rcases D.form x hx with ⟨a,b,h,_⟩|⟨a,b,h,_⟩ <;> simp [h]

theorem unary_pin (hc : Ordered c) (P : Table n → Prop) (w : Site n g) (i : Fin g)
    (hw : w ∈ parents c i) (b : Bool) (hb : ∀ t, P t → onInput c t w = b) :
    UnaryOn c P i := by
  simp only [parents,mem_insert,mem_singleton] at hw
  unfold onInput at hb
  rcases hw with rfl|rfl
  · refine ⟨(c.1 i).2.1,by simp [parents], (c.1 i).2.2 b,fun t ht => ?_⟩
    rw [gate_eval hc,hb t ht]; rfl
  · refine ⟨(c.1 i).1,by simp [parents],fun a => (c.1 i).2.2 a b,fun t ht => ?_⟩
    rw [gate_eval hc,hb t ht]; rfl

theorem remove_on_pins (hc : Ordered c) (D : Candidates c) (s : Finset (Address n))
    (hs : s ⊆ D.pool) (b : Bool) (hb : ∀ x ∈ s, D.bit x = b) :
    ∀ i ∈ s.biUnion D.triple, Removable c (s.biUnion D.triple) (pins s b) i := by
  intro i hi
  obtain ⟨x,hx,ht⟩ := mem_biUnion.mp hi
  obtain ⟨v,hv⟩ := D.force x (hs hx)
  have forced : Frozen c (pins s b) (D.first x) :=
    ⟨v,fun t hp => hv t ((hp x hx).trans (hb x hx).symm)⟩
  have step (j) (h : Sum.inl x ∈ parents c j ∨ node (D.first x) ∈ parents c j) :
      Removable c (s.biUnion D.triple) (pins s b) j := by
    apply Or.inr; apply Or.inl
    rcases h with h|h
    · exact unary_pin hc _ _ _ h b (fun t hp => hp x hx)
    · exact unary_pin hc _ _ _ h v (fun t hp => hv t ((hp x hx).trans (hb x hx).symm))
  rcases D.form x (hs hx) with ⟨a,l,h,ha,hl⟩|⟨a,l,h,ha,hl⟩
  · simp only [h,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact Or.inl forced
    · exact step _ ha
    · exact step _ hl
  · simp only [h,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact Or.inl forced
    · refine Or.inr (Or.inr ⟨ha.2.1,fun j hj => ?_⟩)
      rw [ha.2.2 j hj]
      exact ⟨mem_biUnion.mpr ⟨x,hx,first_mem D x (hs hx)⟩,forced⟩
    · exact step _ (Or.inr hl)

theorem simultaneous (hc : Decides n c) (D : Candidates c) (s : Finset (Address n))
    (hs : s ⊆ D.pool) (hsep : Separate s D.triple)
    (b : Bool) (hb : ∀ x ∈ s, D.bit x = b) :
    ∃ r : ℕ, r + 3 * s.card = g ∧ ∃ d : Decision n r, Ordered d ∧
      ∀ t, pins s b t → (eval d t = true ↔ Yes n t) := by
  obtain ⟨r,h,d,hd,he⟩ := compress hc.1 _ _ (remove_on_pins hc.1 D s hs b hb)
  have hj : (↑s : Set _).PairwiseDisjoint D.triple := fun i hi j hj ne => hsep i hi j hj ne
  have hcard : (s.biUnion D.triple).card = 3 * s.card := by
    rw [card_biUnion hj,sum_congr (rfl : s = s) (g := fun _ => 3)
      (fun i hi => D.three i (hs hi))]
    simp [mul_comm]
  rw [hcard] at h
  exact ⟨r,h,d,hd,fun t hp => by rw [he t hp]; exact hc.2 t⟩

end
end MCSP613
