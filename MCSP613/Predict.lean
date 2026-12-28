import MCSP613.Reach

/-! Unary predictions at the ports. We count a missed exceptional
corner even at an unvisited gate. This suffices for both pin charges. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

def fixedSites (d : Cut c) := seeds d ∪ (innerXor c).biUnion (parents c)

def blocked (d : Cut c) := univ.filter (fun j => portWire c j ∈ fixedSites d)

theorem blocked_le (d : Cut c) : (blocked d).card ≤ 1 + 2*d.q + 2*F c := by
  calc
    _ ≤ (fixedSites d).card := card_le_card_of_injOn (portWire c)
      (fun _ h => (mem_filter.mp h).2) (port_injective c).injOn
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add (seed_bound d) (parent_bound c _))

def demand (K : Corners c) (j : Port c) (b : Bool) : Prop :=
  ∃ i ∈ corners c, ((c.1 i).1 = portWire c j ∧ K.left i = b) ∨
    ((c.1 i).2.1 = portWire c j ∧ K.right i = b)

def unused (d : Cut c) (K : Corners c) :=
  univ.filter (fun j => j ∉ blocked d ∧ ∀ b, ¬demand K j b)

def clash (K : Corners c) :=
  univ.filter (fun j => demand K j true ∧ demand K j false)

def omitted (d : Cut c) (K : Corners c) := blocked d ∪ unused d K ∪ clash K

def predict (K : Corners c) (j : Port c) := if demand K j true then true else false

def wrong (d : Cut c) (K : Corners c) (x : Table n) :=
  (omitted d K)ᶜ.filter (fun j => values c x j ≠ predict K j)

theorem wrong_spec (d : Cut c) (K : Corners c) (x : Table n) (j : Port c)
    (hj : j ∈ wrong d K x) : j ∉ blocked d ∧ j ∉ unused d K ∧ j ∉ clash K ∧
      demand K j (predict K j) ∧ ¬demand K j (values c x j) := by
  obtain ⟨ho,he⟩ := mem_filter.mp hj
  have ht := mem_compl.mp ho
  have hb : j ∉ blocked d := fun h => ht (mem_union_left _ (mem_union_left _ h))
  have hu : j ∉ unused d K := fun h => ht (mem_union_left _ (mem_union_right _ h))
  have hc : j ∉ clash K := fun h => ht (mem_union_right _ h)
  refine ⟨hb,hu,hc,?_⟩
  by_cases h : demand K j true
  · rw [predict,if_pos h] at he ⊢
    have eq := Bool.eq_not_of_ne he
    rw [eq]
    exact ⟨h,fun hf => hc (mem_filter.mpr ⟨mem_univ _,h,hf⟩)⟩
  · rw [predict,if_neg h] at he ⊢
    have eq := Bool.eq_not_of_ne he
    rw [eq]
    refine ⟨?_,h⟩
    by_contra hf
    apply hu
    refine mem_filter.mpr ⟨mem_univ _,hb,?_⟩
    intro b
    cases b <;> assumption

private theorem bad_pin (K : Corners c) (x : Table n) (j : Port c) (b : Bool)
    (h : demand K j b) (he : values c x j ≠ b) :
    portWire c j ∈ (failed K x).biUnion (parents c) := by
  obtain ⟨i,hi,hw⟩ := h
  apply mem_biUnion.mpr
  refine ⟨i,mem_filter.mpr ⟨hi,?_⟩,?_⟩
  · rcases hw with ⟨h1,rfl⟩|⟨h2,rfl⟩
    · exact Or.inl (by rwa [h1,port_value])
    · exact Or.inr (by rwa [h2,port_value])
  · simp only [parents,mem_insert,mem_singleton]
    exact hw.imp (fun h => h.1.symm) (fun h => h.1.symm)

theorem pin_bound (d : Cut c) (K : Corners c) (x : Table n) :
    (clash K).card + (wrong d K x).card ≤ 2 * (failed K x).card := by
  have dis : Disjoint (clash K) (wrong d K x) := disjoint_left.mpr
    (fun j hj hw => (wrong_spec d K x j hw).2.2.1 hj)
  rw [← card_union_of_disjoint dis]
  apply le_trans _ (parent_bound c (failed K x))
  apply card_le_card_of_injOn (portWire c) _ (port_injective c).injOn
  intro j hj
  rcases mem_union.mp hj with hj|hj
  · have hh := (mem_filter.mp hj).2
    by_cases ht : values c x j = true
    · exact bad_pin K x j false hh.2 (by simp [ht])
    · exact bad_pin K x j true hh.1 ht
  · exact bad_pin K x j _ (wrong_spec d K x j hj).2.2.2.1 (mem_filter.mp hj).2

private theorem single_source (d : Cut c) (K : Corners c) (x : Table n) (j : Port c)
    (hr : j ∈ reached d K x) (hb : j ∉ blocked d) (hd : ¬demand K j (values c x j)) :
    portWire c j ∈ (failed K x).image (single K x) := by
  have hfree : portWire c j ∉ fixedSites d := fun h => hb (mem_filter.mpr ⟨mem_univ _,h⟩)
  have ask := (mem_filter.mp hr).2
  cases ask with
  | root h => exact (hfree (mem_union_left _ h)).elim
  | step i hi _ hw =>
    have hp := needs_parents K x i hw
    have hn : i ∈ corners c := mem_sdiff.mpr ⟨mem_univ _,fun h =>
      hfree (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨h,hi⟩,hp⟩))⟩
    have hf : i ∈ failed K x := by
      apply mem_filter.mpr
      refine ⟨hn,?_⟩
      by_contra hm
      unfold misses at hm
      push_neg at hm
      apply hd
      refine ⟨i,hn,?_⟩
      simp only [parents,mem_insert,mem_singleton] at hp
      rcases hp with hl|hr
      · exact Or.inl ⟨hl.symm,hm.1.symm.trans (by rw [← hl,port_value])⟩
      · exact Or.inr ⟨hr.symm,hm.2.symm.trans (by rw [← hr,port_value])⟩
    rw [needs,if_pos hf,mem_singleton] at hw
    exact mem_image.mpr ⟨i,hf,hw.symm⟩

theorem missing_bound (d : Cut c) (K : Corners c) (x : Table n) :
    (unused d K).card + (wrong d K x).card + (reached d K x).card ≤
      Fintype.card (Port c) + (failed K x).card := by
  have dis : Disjoint (unused d K) (wrong d K x) := disjoint_left.mpr
    (fun j hj hw => (wrong_spec d K x j hw).2.1 hj)
  rw [← card_union_of_disjoint dis,← card_union_add_card_inter]
  apply Nat.add_le_add (card_le_univ _)
  apply le_trans _ (card_image_le (f := single K x) (s := failed K x))
  apply card_le_card_of_injOn (portWire c) _ (port_injective c).injOn
  intro j hj
  obtain ⟨he,hr⟩ := mem_inter.mp hj
  rcases mem_union.mp he with h|h
  · have hx := (mem_filter.mp h).2
    exact single_source d K x j hr hx.1 (hx.2 _)
  · have hx := wrong_spec d K x j h
    exact single_source d K x j hr hx.1 hx.2.2.2.2

theorem requests_exist (hc : Optimal n c) (d : Cut c) (hside : d.side = sides c) :
    Nonempty (Requests d) := by
  obtain ⟨K⟩ := corner_exists hc
  refine ⟨{
    reached := fun s => reached d K (probe s)
    bad := fun s => failed K (probe s)
    good_value := fun i => (c.1 i).2.2 (K.left i) (K.right i)
    good := ?_
    bounded := fun s => reach_bound d K (probe s)
    force := trace_forces hc.1 d hside K
    omitted := omitted d K
    U := (unused d K).card
    C := (clash K).card
    omitted_le := ?_
    predict := predict K
    wrong := fun s => wrong d K (probe s)
    unanimous := ?_
    missing := fun s => missing_bound d K (probe s)
    pins := fun s => pin_bound d K (probe s)
  }⟩
  · intro s i hi hf
    have hm : ¬misses K (probe s) i := fun h => hf (mem_filter.mpr ⟨hi,h⟩)
    unfold misses onInput at hm
    push_neg at hm
    rw [signal,gate_eval hc.1.1,hm.1,hm.2]
  · exact (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (blocked_le d) _)) _)
  · intro s i hi hw
    exact Classical.byContradiction fun h => hw (mem_filter.mpr ⟨hi,h⟩)

end
end MCSP613
