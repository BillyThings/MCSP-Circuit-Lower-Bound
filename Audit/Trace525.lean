import MCSP613.Trace

/-! A pivot may use its own certificate. Either mismatching pin of a
corner is sufficient. For each certificate we prove invariance of the
formal simulation, even on port assignments no table realises. -/
namespace Trace525
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

def Enough (K : Corners c) (x : Table n) (Q : Site n g → Prop) (i : Fin g) : Prop :=
  (Q (c.1 i).1 ∧ Q (c.1 i).2.1) ∨
  (i ∈ corners c ∧
    ((Q (c.1 i).1 ∧ onInput c x (c.1 i).1 ≠ K.left i) ∨
     (Q (c.1 i).2.1 ∧ onInput c x (c.1 i).2.1 ≠ K.right i)))

/-- Any requested set obeying these two local rules is admissible.
There is no relation between the choices at different pivots. -/
structure Certificate (d : Cut c) (K : Corners c) (x : Table n) (Q : Site n g → Prop) : Prop where
  root : ∀ w ∈ seeds d, Q w
  localRule : ∀ i, i ∉ rawXor c → Q (node i) → Enough K x Q i

theorem canonical (d : Cut c) (K : Corners c) (x : Table n) :
    Certificate d K x (Ask d K x) := by
  refine ⟨fun _ h => Ask.root h, ?_⟩
  intro i hi ask
  have rule := fun w hw => @Ask.step _ _ _ d K x i hi ask w hw
  by_cases h : i ∈ failed K x
  · obtain ⟨corner,miss⟩ := mem_filter.mp h
    refine Or.inr ⟨corner,?_⟩
    by_cases eq : onInput c x (c.1 i).1 = K.left i
    · exact Or.inr ⟨rule _ (by simp [needs,h,single,eq]), miss.resolve_left (not_not.mpr eq)⟩
    · exact Or.inl ⟨rule _ (by simp [needs,h,single,eq]), eq⟩
  · exact Or.inl ⟨rule _ (by simp [needs,h,parents]),rule _ (by simp [needs,h,parents])⟩

variable {d : Cut c} {K : Corners c} {x : Table n} {Q : Site n g → Prop}

theorem forced_pin {i : Fin g} (h : Enough K x Q i) (v : Site n g → Bool)
    (hgood : ∀ w ∈ parents c i, Q w → v w = onInput c x w) :
    (c.1 i).2.2 (v (c.1 i).1) (v (c.1 i).2.1) =
    (c.1 i).2.2 (onInput c x (c.1 i).1) (onInput c x (c.1 i).2.1) := by
  have l := hgood (c.1 i).1 (by simp [parents])
  have r := hgood (c.1 i).2.1 (by simp [parents])
  rcases h with ⟨a,b⟩ | ⟨hc,⟨a,ne⟩|⟨b,ne⟩⟩
  · rw [l a,r b]
  · rw [l a,K.rule i hc,K.rule i hc (onInput c x _)]
    simp [ne]
  · rw [r b,K.rule i hc,K.rule i hc (onInput c x _)]
    simp [ne]

/-- Take the earliest disagreement among *requested* gates only.
Unrequested parents may differ freely. -/
theorem invariant (hc : Ordered c) (cert : Certificate d K x Q)
    (z : Bits c) (matchPort : ∀ j, Q (portWire c j) → z j = values c x j) :
    ∀ i, Q (node i) → simulated c z i = run c x g i := by
  let bad := univ.filter fun i => Q (node i) ∧ simulated c z i ≠ run c x g i
  intro j hj
  by_contra h
  obtain ⟨i,hi,first⟩ := exists_min_image bad Fin.val
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj,h⟩⟩
  obtain ⟨qi,ne⟩ := (mem_filter.mp hi).2
  apply ne
  have ho : Ordered (replaced c z) := hc
  rw [simulated,gate_eval ho]
  by_cases hp : i ∈ rawXor c
  · simp only [replaced,dif_pos hp]
    exact matchPort (.inl ⟨i,hp⟩) qi
  simp only [replaced,dif_neg hp]
  rw [gate_eval hc]
  apply forced_pin (cert.localRule i hp qi) (MCSP613.read (cutInput c z) (simulated c z))
  intro w hw hwq
  simp only [parents,mem_insert,mem_singleton] at hw
  rcases w with a|(k|_)
  · have ha := touched_direct i hp a (hw.imp Eq.symm Eq.symm)
    simp only [MCSP613.read,cutInput,dif_pos ha,onInput]
    exact matchPort (.inr ⟨a,ha⟩) hwq
  · have earlier : k.val < i.val := by
      change available i.val (Sum.inr (Sum.inl k) : Site n g)
      exact hw.elim (fun e => e.symm ▸ (hc i).1) (fun e => e.symm ▸ (hc i).2)
    by_contra disagree
    exact (not_le_of_gt earlier) (first k (mem_filter.mpr ⟨mem_univ _,hwq,disagree⟩))
  · rfl

/-- A mismatch at a marked side must be witnessed at its non-raw pin.
If both are raw, the side is constant. -/
theorem sides_fixed (hc : Ordered c) (cert : Certificate d K x Q)
    (z : Bits c) (h : ∀ i, Q (node i) → simulated c z i = run c x g i) :
    agrees d.marks (sides c (values c x)) (sides c z) := by
  let val (y : Bits c) := MCSP613.read (fun _ : Address n => false) (simulated c y)
  have fixed (w : Site n g) (hw : Q w ∨ ∃ a, w = .inl a) :
      val (values c x) w = val z w := by
    rcases w with a|(k|_)
    · rfl
    · have hk : Q (node k) := hw.resolve_right (by simp)
      exact (congrFun (simulate_values hc x) k).trans (h k hk).symm
    · rfl
  rintro (i|a) hi
  · have root := cert.root _ (mem_insert_of_mem (mem_image_of_mem (markedWire c) hi))
    have both : (Q (c.1 i.val).1 ∨ ∃ a, (c.1 i.val).1 = .inl a) ∧
        (Q (c.1 i.val).2.1 ∨ ∃ a, (c.1 i.val).2.1 = .inl a) := by
      simp only [markedWire] at root
      split at root
      · exact ⟨Or.inr (by assumption),Or.inl root⟩
      · obtain ⟨b,hb⟩ := (mem_filter.mp i.property).2
        exact ⟨Or.inl root,Or.inr ⟨b,hb.resolve_left (fun e => by
          next no => exact no ⟨b,e⟩)⟩⟩
    exact congrArg₂ (c.1 i.val).2.2 (fixed _ both.1) (fixed _ both.2)
  · rfl

def output (c : Decision n g) (z : Bits c) := eval (replaced c z) (cutInput c z)

theorem output_fixed (hn : ∀ a, c.2.1 ≠ .inl a) (z : Bits c)
    (h : ∀ i, Q (node i) → simulated c z i = run c x g i) (ho : Q c.2.1) :
    output c z = eval c x := by
  change xor (MCSP613.read (cutInput c z) (simulated c z) c.2.1) c.2.2 =
    xor (MCSP613.read x (run c x g) c.2.1) c.2.2
  apply congrArg (fun b => xor b c.2.2)
  generalize c.2.1 = w at ho hn ⊢
  rcases w with a|(i|_)
  · exact (hn a rfl).elim
  · exact h i ho
  · rfl

theorem completion (hc : Decides n c) (cert : Certificate d K x Q) (z : Bits c)
    (matchPort : ∀ j, Q (portWire c j) → z j = values c x j) :
    output c z = eval c x ∧ agrees d.marks (sides c (values c x)) (sides c z) := by
  have h := invariant hc.1 cert z matchPort
  exact ⟨output_fixed (output_not_raw hc) z h (cert.root _ (mem_insert_self _ _)),
    sides_fixed hc.1 cert z h⟩

theorem all_yes (hc : Decides n c) (hside : d.side = sides c) (hx : Yes n x)
    (cert : Certificate d K x Q) (S : Finset (Port c))
    (hs : ∀ j, Q (portWire c j) → j ∈ S) : Forces d x S := by
  intro z hz
  obtain ⟨result,marks⟩ := completion hc cert z (fun j hj => hz j (hs j hj))
  refine ⟨by rw [hside]; exact marks,?_⟩
  intro u hu
  have real : output c z = eval c u := by
    apply output_fixed (Q := fun _ => True) (output_not_raw hc) z _ trivial
    intro i _
    rw [← hu,simulate_values hc.1]
  exact real.symm.trans (result.trans ((hc.2 x).mpr hx))

theorem trace_forces (hc : Decides n c) (d : Cut c) (hside : d.side = sides c)
    (K : Corners c) (s : Sample n) : Forces d (probe s) (reached d K (probe s)) :=
  all_yes hc hside (probe_yes s) (canonical d K _) _
    (fun _ hj => mem_filter.mpr ⟨mem_univ _,hj⟩)

end
end Trace525
#check Trace525.completion
#check Trace525.all_yes
#check Trace525.trace_forces
#print axioms Trace525.trace_forces
