import MCSP613.Rows

/-! Step 5.24. Independent construction of a cut. Characterise exactly
which side differences lift and rule out surplus port assignments.
Mark only nonconstant side coordinates in multi-anchor components. -/
namespace Repair524
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

/-- Evaluate an XOR/XNOR row with an arbitrary assignment to prior gates. -/
theorem split (x : Table n) (z : Bits c) (i : ↥(rawXor c)) :
    (c.1 i).2.2 (MCSP613.read x (simulated c z) (c.1 i).1)
      (MCSP613.read x (simulated c z) (c.1 i).2.1) =
    addBits (rowsMap c x) (sides c z) (.inl i) := by
  have decomp (w : Wire (Address n) g) : MCSP613.read x (simulated c z) w =
      xor (rawPart x w) (MCSP613.read (fun _ => false) (simulated c z) w) := by
    rcases w with _ | (_|_) <;> simp [rawPart,MCSP613.read]
  obtain ⟨b,hb⟩ := (mem_filter.mp ((mem_filter.mp i.property).1 : i.val ∈ allXor c)).2
  rw [decomp (c.1 i).1,decomp (c.1 i).2.1]
  simp only [addBits,rowsMap,sides,Sum.elim_inl,hb,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

/-- Any fixed point of the actual wiring agrees with the run. -/
theorem unique (hc : Ordered c) (x : Table n) (f : Fin g → Bool)
    (h : ∀ i, (c.1 i).2.2 (MCSP613.read x f (c.1 i).1) (MCSP613.read x f (c.1 i).2.1) = f i) :
    run c x g = f := by
  funext i
  induction i using WellFounded.induction (measure (fun i : Fin g => i.val)).wf with
  | h i ih =>
    have rd (w : Wire (Address n) g) (a : available i.val w) :
        MCSP613.read x (run c x g) w = MCSP613.read x f w := by
      rcases w with _ | (j|_)
      · rfl
      · exact ih j a
      · rfl
    rw [gate_eval hc,rd _ (hc i).1,rd _ (hc i).2,h]

theorem fixed (hc : Ordered c) (x : Table n) (z : Bits c)
    (h : ∀ a : ↥(direct c), z (.inr a) = x a.val) (i : Fin g)
    (hi : i ∉ rawXor c) : (c.1 i).2.2 (MCSP613.read x (simulated c z) (c.1 i).1)
        (MCSP613.read x (simulated c z) (c.1 i).2.1) = simulated c z i := by
  have same (w : Wire (Address n) g)
      (hw : (c.1 i).1 = w ∨ (c.1 i).2.1 = w) :
      MCSP613.read (cutInput c z) (simulated c z) w = MCSP613.read x (simulated c z) w := by
    rcases w with a | (j|_)
    · have ha := touched_direct i hi a hw
      simp only [MCSP613.read,cutInput,dif_pos ha,h]
    · rfl
    · rfl
  have eq := gate_eval (c := replaced c z) hc (cutInput c z) i
  change simulated c z i = ((replaced c z).1 i).2.2 (MCSP613.read _ (simulated c z) _) (MCSP613.read _ (simulated c z) _) at eq
  simp only [replaced,dif_neg hi] at eq
  exact (eq.trans (congrArg₂ (c.1 i).2.2 (same _ (Or.inl rfl)) (same _ (Or.inr rfl)))).symm

theorem bypass (hc : Ordered c) (z : Bits c) (i : ↥(rawXor c)) :
    simulated c z i = z (.inl i) := by
  unfold simulated
  rw [gate_eval (c := replaced c z) hc]
  simp only [replaced,dif_pos i.property]

theorem consistent (hc : Ordered c) (x : Table n) (z : Bits c) :
    values c x = z ↔ z = addBits (rowsMap c x) (sides c z) := by
  constructor
  · rintro rfl
    funext j
    rcases j with i|a
    · rw [← split,simulate_values hc]
      exact gate_eval hc x _
    · exact (Bool.xor_false _).symm
  intro h
  have dir (a : ↥(direct c)) : z (.inr a) = x a.val :=
    (congrFun h (.inr a)).trans (Bool.xor_false _)
  have matchRun : run c x g = simulated c z := by
    apply unique hc
    intro i
    by_cases hi : i ∈ rawXor c
    · exact ((split x z ⟨i,hi⟩).trans (congrFun h (.inl ⟨i,hi⟩)).symm).trans
        (bypass hc z ⟨i,hi⟩).symm
    · exact fixed hc x z dir i hi
  funext j
  rcases j with i|a
  · exact (congrFun matchRun i.val).trans (bypass hc z i)
  · exact (dir a).symm

def Compatible (v : Layout c) (b : Bits c) : Prop :=
  (∀ i, anchor v i = none → b i = false) ∧
  (∀ i j, code v i = code v j → b i = b j)

theorem edge_eq (v : Layout c) (x : Table n)
    (zero : ∀ j, anchor v j = none → rowsMap c x j = false)
    (i j : Port c) (e : code v i = code v j) :
    rowsMap c x i = rowsMap c x j := by
  have hi := row_shape v i
  have hj := row_shape v j
  unfold code at e
  cases a : anchor v i with
  | none =>
    have b : anchor v j = none := by cases u : anchor v j <;> simp_all
    exact (zero i a).trans (zero j b).symm
  | some p =>
    rw [a] at hi e
    cases b : anchor v j with
    | none => simp [b] at e
    | some q =>
      rw [b] at hj e
      simp only [Option.map,Option.some.injEq] at e
      rw [hi,hj]
      exact (comp_eq v p q).mp e x zero

def correction (v : Layout c) (b : Bits c) (a : Address n) : Bool :=
  decide (∃ i, code v i = some (Component v a) ∧ b i = true)

theorem solve (v : Layout c) (b : Bits c) (h : Compatible v b) :
    rowsMap c (correction v b) = b := by
  funext i
  have hs := row_shape v i
  cases e : anchor v i with
  | none =>
    rw [e] at hs
    obtain ⟨x,y,eq⟩ := hs.1
    have xy : Component v x = Component v y := by
      apply (comp_eq _ _ _).mpr
      intro u hu
      have h0 := hu i e
      rw [eq] at h0
      simpa using h0
    rw [eq,h.1 i e]
    simp [correction,xy]
  | some a =>
    rw [e] at hs
    rw [hs]
    have eq : code v i = some (Component v a) := by simp [code,e]
    apply Bool.eq_iff_iff.mpr
    rw [correction,decide_eq_true_eq]
    exact ⟨fun ⟨j,hj,bj⟩ => (h.2 i j (eq.trans hj.symm)).trans bj,fun bi => ⟨i,eq,bi⟩⟩

theorem repair_iff (v : Layout c) (z z' : Bits c) :
    (∃ w, rowsMap c w = addBits (sides c z) (sides c z')) ↔
    Compatible v (addBits (sides c z) (sides c z')) := by
  have edges (j) (hj : anchor v j = none) :
      addBits (sides c z) (sides c z') j = false := by
    have h := row_shape v j
    rw [hj] at h
    simp [addBits,h.2 z z']
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨edges,?_⟩
    rw [← hw]
    exact edge_eq v w (by rwa [hw])
  · exact fun h => ⟨_,solve v _ h⟩


def shared (v : Layout c) :=
  univ.filter (fun i => anchor v i ≠ none ∧ ∃ j, j ≠ i ∧ code v i = code v j)

def marked (v : Layout c) :=
  (shared v).filter (fun i => ∃ z z', sides c z i ≠ sides c z' i)

theorem repair (v : Layout c) (z z' : Bits c)
    (ha : agrees (marked v) (sides c z) (sides c z')) :
    rowsMap c (correction v (addBits (sides c z) (sides c z'))) =
      addBits (sides c z) (sides c z') := by
  have edge (i) (hi : anchor v i = none) :
      addBits (sides c z) (sides c z') i = false := by
    have h := row_shape v i
    rw [hi] at h
    simp [addBits,h.2 z z']
  have zero (i j) (hne : j ≠ i) (h : code v i = code v j) :
      addBits (sides c z) (sides c z') i = false := by
    by_cases hi : anchor v i = none
    · exact edge _ hi
    have hs : i ∈ shared v := mem_filter.mpr ⟨mem_univ _,hi,j,hne,h⟩
    have he : sides c z i = sides c z' i := by
      by_contra e
      exact e (ha i (mem_filter.mpr ⟨hs,z,z',e⟩))
    simp [addBits,he]
  apply solve
  refine ⟨edge,fun i j h => ?_⟩
  by_cases e : i = j
  · rw [e]
  exact (zero i j (Ne.symm e) h).trans (zero j i e h.symm).symm

/-- Independently choose a least numbered anchor per component.
No coordinate of a two-raw row is ever removed at this stage. -/
theorem selection (v : Layout c) :
    ∃ s, Spans c s ∧ s.card ≤ size n ∧
      (shared v).card ≤ 2 * (Fintype.card (Port c) - s.card) := by
  let idx := Fintype.equivFin (Port c)
  let keep := univ.filter (fun i => anchor v i = none ∨
      ∀ j, code v i = code v j → idx i ≤ idx j)
  have edge (i) (hi : anchor v i = none) : i ∈ keep :=
    mem_filter.mpr ⟨mem_univ _,Or.inl hi⟩
  have smallest (i) : ∃ j ∈ keep, code v i = code v j := by
    let fiber := univ.filter (fun j => code v i = code v j)
    obtain ⟨j,hj,hm⟩ := exists_min_image fiber idx
      ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have h := (mem_filter.mp hj).2
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,Or.inr (fun k he =>
      hm k (mem_filter.mpr ⟨mem_univ _,h.trans he⟩))⟩,h⟩
  have spans : Spans c keep := by
    apply spans_zero
    intro x hx i
    obtain ⟨j,hj,he⟩ := smallest i
    exact (edge_eq v x (fun k hk => hx k (edge k hk)) i j he).trans (hx _ hj)
  have minimal (i) (hi : i ∈ shared v ∩ keep) :
      ∀ j, code v i = code v j → idx i ≤ idx j := by
    obtain ⟨hi,hk⟩ := mem_inter.mp hi
    exact (mem_filter.mp hk).2.resolve_left (mem_filter.mp hi).2.1
  have uniqueCode : Set.InjOn (code v) ↑(shared v ∩ keep) := by
    intro i hi j hj eq
    exact idx.injective (le_antisymm (minimal _ hi _ eq) (minimal _ hj _ eq.symm))
  have reuse : (shared v ∩ keep).image (code v) ⊆ keepᶜ.image (code v) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,ne,he⟩ := (mem_filter.mp (mem_inter.mp hi).1).2.2
    refine mem_image.mpr ⟨j,mem_compl.mpr (fun hj => ?_),he.symm⟩
    have hne : anchor v j ≠ none := by
      intro e
      have ha := (mem_filter.mp (mem_inter.mp hi).1).2.1
      cases h : anchor v i <;> simp [code,h,e] at ha he
    have hm := (mem_filter.mp hj).2.resolve_left hne
    exact ne (idx.injective (le_antisymm (hm i he.symm) (minimal _ hi j he)))
  obtain ⟨s,hs,hspan,hsize⟩ := select_rows keep spans
  refine ⟨s,hspan,hsize,?_⟩
  have h1 : (shared v ∩ keep).card ≤ keepᶜ.card := by
    rw [← card_image_of_injOn uniqueCode]
    exact (card_le_card reuse).trans card_image_le
  have h2 : (shared v \ keep).card ≤ keepᶜ.card := by
    apply card_le_card
    intro i hi
    exact mem_compl.mpr (mem_sdiff.mp hi).2
  have h3 := card_sdiff_add_card_inter (shared v) keep
  have h4 := card_le_card hs
  rw [card_compl] at h1 h2
  omega

theorem precise_cut (hc : Decides n c) (v : Layout c) :
    ∃ d : Cut c, d.side = sides c ∧ d.A = rowsMap c ∧ d.marks = marked v ∧
    d.marks.card + ((shared v) \ d.marks).card ≤ 2*d.q := by
  obtain ⟨s,span,hsize,bound⟩ := selection v
  have sub : marked v ⊆ shared v := filter_subset _ _
  let d : Cut c := ⟨rowsMap c,rows_add c,sides c,consistent hc.1,simulation_verdict hc,
    s,hsize,span,marked v,(card_le_card sub).trans bound,fun z z' h => ⟨_,repair v z z' h⟩⟩
  refine ⟨d,rfl,rfl,rfl,?_⟩
  change (marked v).card + (shared v \ marked v).card ≤ 2 * (Fintype.card (Port c) - s.card)
  rw [add_comm,card_sdiff_add_card_eq_card sub]
  exact bound

theorem cut_exists (hc : Decides n c) (v : Layout c) :
    ∃ d : Cut c, d.side = sides c ∧ d.A = rowsMap c := by
  obtain ⟨d,h,k,_⟩ := precise_cut hc v
  exact ⟨d,h,k⟩

end
end Repair524
#check Repair524.repair_iff
#check Repair524.precise_cut
#print axioms Repair524.cut_exists
