import MCSP613.Predict

/-! Count distinct physical requests for any one input. The policy and the
sets of visits may be chosen anew at every input. The exact identity keeps
the loss from overlaps, unused expansion slots and unvisited gates. -/
namespace Reach525
noncomputable section
open Finset MCSP613
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

def internal (c : Decision n g) := (univ : Finset (Fin g)) \ rawXor c

theorem internal_card (c : Decision n g) : (internal c).card = F c + L c := by
  have h : (internal c).card + M c = g := by
    unfold internal M
    rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
  have := gate_count c
  omega

theorem failed_internal (K : Corners c) (x : Table n) : failed K x ⊆ internal c := by
  intro i hi
  have no := (mem_sdiff.mp (mem_filter.mp hi).1).2
  exact mem_sdiff.mpr ⟨mem_univ _,fun h => no (mem_filter.mp h).1⟩

theorem visits_internal (d : Cut c) (K : Corners c) (x : Table n) :
    visited d K x ⊆ internal c :=
  fun _ hi => mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩

def physical (c : Decision n g) : (Fin g ⊕ Port c) → Site n g :=
  Sum.elim node (portWire c)

def seen (V : Finset (Fin g)) (R : Finset (Port c)) :=
  (V.disjSum R).image (physical c)

theorem separate {V : Finset (Fin g)} (hv : V ⊆ internal c) (R : Finset (Port c)) :
    (seen V R).card = V.card + R.card := by
  have sep (i : Fin g) (hi : i ∈ V) (p : Port c) : node i ≠ portWire c p := by
    have h := (mem_sdiff.mp (hv hi)).2
    rcases p with j|a
    · intro e
      have u : i = j.val := by simpa [portWire,node] using e
      exact h (u.symm ▸ j.property)
    · simp [node,portWire]
  have inj : Set.InjOn (physical c) ↑(V.disjSum R) := by
    rintro (i|p) hi (j|q) hj eq
    · simpa [physical,node] using eq
    · exact (sep i (inl_mem_disjSum.mp hi) q eq).elim
    · exact (sep j (inl_mem_disjSum.mp hj) p eq.symm).elim
    · exact congrArg Sum.inr (port_injective c eq)
  rw [seen,card_image_of_injOn inj,card_disjSum]

/-- B records failed gates, V visited gates and R reached ports. The only
upper bounds on an expansion are one request on a failure and two otherwise. -/
structure Policy (c : Decision n g) where
  roots : Finset (Site n g)
  B : Finset (Fin g)
  V : Finset (Fin g)
  R : Finset (Port c)
  req : Fin g → Finset (Site n g)
  failures : B ⊆ internal c
  visits : V ⊆ internal c
  cover : seen V R ⊆ roots ∪ V.biUnion req
  lies : ∀ i ∈ V, req i ⊆ parents c i
  one : ∀ i ∈ V, i ∈ B → (req i).card ≤ 1

namespace Policy
variable (P : Policy c)

def sites := P.roots ∪ P.V.biUnion P.req
def total := ∑ i ∈ P.V, (P.req i).card
def repeatCount := P.roots.card + P.total - P.sites.card
def outside := P.sites \ seen P.V P.R
def slack := P.V.card + (P.V \ P.B).card - P.total
def skipped := (internal c \ P.B) \ P.V

end Policy

section
open Policy
variable (P : Policy c)

theorem capacity : P.total ≤ P.V.card + (P.V \ P.B).card := by
  rw [show P.V \ P.B = P.V.filter (fun i => i ∉ P.B) by ext i; simp]
  rw [card_filter,card_eq_sum_ones P.V,← sum_add_distrib]
  refine sum_le_sum ?_
  intro i hi
  by_cases h : i ∈ P.B
  · simpa [h] using P.one i hi h
  · simpa [h] using (card_le_card (P.lies i hi)).trans (parent_card c i)

theorem balance :
    P.R.card + P.B.card + P.skipped.card + P.slack + P.repeatCount + P.outside.card =
      P.roots.card + F c + L c := by
  have hs : P.sites.card ≤ P.roots.card + P.total :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
  have ho : P.outside.card + (seen P.V P.R).card = P.sites.card :=
    card_sdiff_add_card_eq_card P.cover
  rw [separate P.visits] at ho
  have sub : P.V \ P.B ⊆ internal c \ P.B :=
    fun _ h => mem_sdiff.mpr ⟨P.visits (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have he : P.skipped.card + (P.V \ P.B).card = (internal c \ P.B).card := by
    have eq : P.skipped = (internal c \ P.B) \ (P.V \ P.B) := by
      ext i
      simp only [skipped,mem_sdiff]
      tauto
    rw [eq,card_sdiff_add_card_eq_card sub]
  have hb := card_sdiff_add_card_eq_card P.failures
  rw [internal_card] at hb
  have ht := capacity P
  unfold slack repeatCount
  omega
end

theorem asked_sites (d : Cut c) (K : Corners c) (x : Table n) :
    seen (visited d K x) (reached d K x) ⊆
      seeds d ∪ (visited d K x).biUnion (needs K x) := by
  intro w hw
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
  have ask : Ask d K x (physical c j) := by
    rcases j with i|p
    · exact (mem_filter.mp (inl_mem_disjSum.mp hj)).2.2
    · exact (mem_filter.mp (inr_mem_disjSum.mp hj)).2
  cases ask with
  | root h => exact mem_union_left _ h
  | step i hi hq h =>
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi,hq⟩,h⟩)

def actual (d : Cut c) (K : Corners c) (x : Table n) : Policy c where
  roots := seeds d
  B := failed K x
  V := visited d K x
  R := reached d K x
  req := needs K x
  failures := failed_internal K x
  visits := visits_internal d K x
  cover := asked_sites d K x
  lies := fun i _ => needs_parents K x i
  one := fun i _ h => by simp [needs,h]

theorem exact_reach (d : Cut c) (K : Corners c) (x : Table n) :
    let P := actual d K x
    (reached d K x).card + (failed K x).card + P.skipped.card + P.slack +
      P.repeatCount + P.outside.card = (seeds d).card + F c + L c :=
  balance (actual d K x)

theorem reach_bound (d : Cut c) (K : Corners c) (x : Table n) :
    (reached d K x).card + (failed K x).card ≤ 1 + 2*d.q + F c + L c := by
  have h := exact_reach d K x
  dsimp only at h
  have := seed_bound d
  omega

/-- The static demand at a non-omitted port is the same on every input.
The trace need not reach the port on all, or even most, inputs. -/
theorem unique_demand (d : Cut c) (K : Corners c) (j : Port c) (h : j ∉ omitted d K)
    (b : Bool) : demand K j b ↔ b = predict K j := by
  have blk : j ∉ blocked d := fun a => h (mem_union_left _ (mem_union_left _ a))
  have use : ∃ v, demand K j v := by
    by_contra! hn
    exact h (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,blk,hn⟩)))
  have clean (a : demand K j true) (k : demand K j false) : False :=
    h (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a,k⟩))
  unfold predict
  by_cases ht : demand K j true
  · have hf : ¬demand K j false := clean ht
    cases b <;> simp [ht,hf]
  · have hf : demand K j false := by
      obtain ⟨v,hv⟩ := use
      cases v
      · exact hv
      · exact (ht hv).elim
    cases b <;> simp [ht,hf]

/-- The last request for any unblocked reached source is from a non-parity
gate. This uses only the inclusion of requests in the physical pin sets. -/
theorem source (d : Cut c) (P : Policy c) (hr : P.roots = seeds d)
    (j : Port c) (hj : j ∈ P.R) (hb : j ∉ blocked d) :
    ∃ i ∈ P.V, i ∈ corners c ∧ portWire c j ∈ P.req i := by
  have free : portWire c j ∉ fixedSites d :=
    fun h => hb (mem_filter.mpr ⟨mem_univ _,h⟩)
  have paid : portWire c j ∈ seen P.V P.R :=
    mem_image.mpr ⟨.inr j,inr_mem_disjSum.mpr hj,rfl⟩
  have path := P.cover paid
  rw [hr] at path
  have move := (mem_union.mp path).resolve_left (fun h => free (mem_union_left _ h))
  obtain ⟨i,vi,pin⟩ := mem_biUnion.mp move
  refine ⟨i,vi,mem_sdiff.mpr ⟨mem_univ _,?_⟩,pin⟩
  intro h
  have e : i ∈ innerXor c := mem_sdiff.mpr ⟨h,(mem_sdiff.mp (P.visits vi)).2⟩
  exact free (mem_union_right _ (mem_biUnion.mpr ⟨i,e,P.lies i vi pin⟩))

theorem request_demand (K : Corners c) (j : Port c) (i : Fin g)
    (hi : i ∈ corners c) (pin : portWire c j ∈ parents c i) :
    demand K j (K.left i) ∨ demand K j (K.right i) := by
  simp only [parents,mem_insert,mem_singleton] at pin
  rcases pin with e|e
  · exact Or.inl ⟨i,hi,Or.inl ⟨e.symm,rfl⟩⟩
  · exact Or.inr ⟨i,hi,Or.inr ⟨e.symm,rfl⟩⟩

theorem unused_disjoint (d : Cut c) (P : Policy c) (hr : P.roots = seeds d) (K : Corners c) :
    Disjoint (unused d K) P.R := by
  rw [disjoint_left]
  intro j hj r
  obtain ⟨_,hb,hn⟩ := mem_filter.mp hj
  obtain ⟨i,vi,ci,pin⟩ := source d P hr j r hb
  exact (request_demand K j i ci (P.lies i vi pin)).elim (hn _) (hn _)

def failedSites (P : Policy c) := (P.V ∩ P.B).biUnion P.req

theorem active_cap (P : Policy c) : (failedSites P).card ≤ (P.V ∩ P.B).card := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ P.V ∩ P.B, 1 := sum_le_sum fun i hi =>
      P.one i (mem_inter.mp hi).1 (mem_inter.mp hi).2
    _ = _ := by simp

theorem reached_wrong (d : Cut c) (K : Corners c) (x : Table n)
    (P : Policy c) (hr : P.roots = seeds d) (hB : P.B = failed K x) :
    ((wrong d K x) ∩ P.R).card ≤ (failedSites P).card := by
  apply card_le_card_of_injOn (portWire c) _ (port_injective c).injOn
  intro j hj
  obtain ⟨hw,r⟩ := mem_inter.mp hj
  obtain ⟨e,ne⟩ := mem_filter.mp hw
  have ho := mem_compl.mp e
  have hb : j ∉ blocked d := fun b => ho (mem_union_left _ (mem_union_left _ b))
  obtain ⟨i,vi,ci,pin⟩ := source d P hr j r hb
  have miss : misses K x i := by
    have q := P.lies i vi pin
    simp only [parents,mem_insert,mem_singleton] at q
    rcases q with m|m
    · have y := (unique_demand d K j ho (K.left i)).mp ⟨i,ci,Or.inl ⟨m.symm,rfl⟩⟩
      exact Or.inl (fun eq => ne (by rw [← port_value,m,eq,y]))
    · have y := (unique_demand d K j ho (K.right i)).mp ⟨i,ci,Or.inr ⟨m.symm,rfl⟩⟩
      exact Or.inr (fun eq => ne (by rw [← port_value,m,eq,y]))
  exact mem_biUnion.mpr ⟨i,mem_inter.mpr ⟨vi,hB.symm ▸ mem_filter.mpr ⟨ci,miss⟩⟩,pin⟩

/-- Four disjoint numerical losses. Ports used neither in this trace nor
in the exceptional sets, failures off the trace, repeated single requests,
and failure targets other than reached wrong ports. -/
theorem exact_missing (d : Cut c) (K : Corners c) (x : Table n)
    (P : Policy c) (hr : P.roots = seeds d) (hB : P.B = failed K x) :
    let U := unused d K
    let W := wrong d K x
    U.card + W.card + P.R.card +
      (U ∪ W ∪ P.R)ᶜ.card + (P.B \ P.V).card +
      ((P.V ∩ P.B).card - (failedSites P).card) +
      ((failedSites P).card - (W ∩ P.R).card) =
      Fintype.card (Port c) + P.B.card := by
  let U := unused d K
  let W := wrong d K x
  have uw : Disjoint U W := by
    rw [disjoint_left]
    intro j u w
    exact mem_compl.mp (mem_filter.mp w).1 (mem_union_left _ (mem_union_right _ u))
  have ur : Disjoint U P.R := unused_disjoint d P hr K
  have a : (U ∪ W ∪ P.R).card = U.card + (W ∪ P.R).card := by
    rw [union_assoc,card_union_of_disjoint (disjoint_union_right.mpr ⟨uw,ur⟩)]
  have b := card_union_add_card_inter W P.R
  have cap : (U ∪ W ∪ P.R)ᶜ.card + (U ∪ W ∪ P.R).card = Fintype.card (Port c) := by
    rw [card_compl,Nat.sub_add_cancel (card_le_univ _)]
  have v := card_sdiff_add_card_inter P.B P.V
  rw [inter_comm P.B P.V] at v
  have h1 := active_cap P
  have h2 : (W ∩ P.R).card ≤ (failedSites P).card := reached_wrong d K x P hr hB
  dsimp only
  unfold U W at *
  omega

theorem missing_bound (d : Cut c) (K : Corners c) (x : Table n) :
    (unused d K).card + (wrong d K x).card + (reached d K x).card ≤
      Fintype.card (Port c) + (failed K x).card := by
  have e := exact_missing d K x (actual d K x) rfl rfl
  dsimp only [actual] at e
  omega

def badLeft (K : Corners c) (x : Table n) :=
  (corners c).filter (fun i => onInput c x (c.1 i).1 ≠ K.left i)

def badRight (K : Corners c) (x : Table n) :=
  (corners c).filter (fun i => onInput c x (c.1 i).2.1 ≠ K.right i)

theorem bad_union (K : Corners c) (x : Table n) :
    badLeft K x ∪ badRight K x = failed K x := by
  ext i
  simp only [badLeft,badRight,failed,misses,mem_union,mem_filter]
  tauto

theorem pin_sources (K : Corners c) (x : Table n) (j : Port c) (b : Bool)
    (h : demand K j b) (he : values c x j ≠ b) :
    portWire c j ∈ (badLeft K x).image (fun i => (c.1 i).1) ∪
      (badRight K x).image (fun i => (c.1 i).2.1) := by
  obtain ⟨i,hi,⟨hw,rfl⟩|⟨hw,rfl⟩⟩ := h
  · exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by rwa [hw,port_value]⟩,hw⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by rwa [hw,port_value]⟩,hw⟩)

/-- Only a gate missing its corner on both pins can pay twice. -/
theorem sharpened_pins (d : Cut c) (K : Corners c) (x : Table n) :
    (clash K).card + (wrong d K x).card ≤
      (failed K x).card + (badLeft K x ∩ badRight K x).card := by
  have dis : Disjoint (clash K) (wrong d K x) := by
    rw [disjoint_left]
    intro j hj hw
    exact mem_compl.mp (mem_filter.mp hw).1 (mem_union_right _ hj)
  rw [← card_union_of_disjoint dis,← bad_union,card_union_add_card_inter]
  calc
    _ ≤ ((badLeft K x).image (fun i => (c.1 i).1) ∪
          (badRight K x).image (fun i => (c.1 i).2.1)).card := by
      apply card_le_card_of_injOn (portWire c) _ (port_injective c).injOn
      intro j hj
      rcases mem_union.mp hj with h|h
      · obtain ⟨ht,hf⟩ := (mem_filter.mp h).2
        by_cases q : values c x j = true
        · exact pin_sources K x j false hf (by simp [q])
        · exact pin_sources K x j true ht q
      · obtain ⟨ho,he⟩ := mem_filter.mp h
        exact pin_sources K x j _ ((unique_demand d K j (mem_compl.mp ho) _).mpr rfl) he
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem pin_bound (d : Cut c) (K : Corners c) (x : Table n) :
    (clash K).card + (wrong d K x).card ≤ 2 * (failed K x).card := by
  have h : badLeft K x ∩ badRight K x ⊆ failed K x := by
    rw [← bad_union]
    exact fun _ hi => mem_union_left _ (mem_inter.mp hi).1
  rw [two_mul]
  exact (sharpened_pins d K x).trans (Nat.add_le_add_left (card_le_card h) _)

end
end Reach525

#print axioms Reach525.reach_bound
#print axioms Reach525.missing_bound
#print axioms Reach525.pin_bound
