import MCSP613.Corner
import MCSP613.Packing

/-! Simultaneous deletion. A redundant slot can be replaced by a
constant or a unary function of an earlier wire, or it can become
entirely private to slots already forced to constants. The resulting
network is explicitly reindexed in topological order. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

def Frozen (c : Decision n g) (P : Table n → Prop) (i : Fin g) :=
  ∃ b, ∀ x, P x → run c x g i = b

def UnaryOn (c : Decision n g) (P : Table n → Prop) (i : Fin g) :=
  ∃ w ∈ parents c i, ∃ f : Bool → Bool, ∀ x, P x → run c x g i = f (onInput c x w)

def PrivateTo (c : Decision n g) (T : Finset (Fin g)) (P : Table n → Prop) (i : Fin g) :=
  c.2.1 ≠ node i ∧ ∀ j, node i ∈ parents c j → j ∈ T ∧ Frozen c P j

def Removable (c : Decision n g) (T : Finset (Fin g)) (P : Table n → Prop) (i : Fin g) :=
  Frozen c P i ∨ UnaryOn c P i ∨ PrivateTo c T P i

private def Relevant (c : Decision n g) (T : Finset (Fin g)) (P : Table n → Prop)
    (w : Site n g) :=
  c.2.1 = w ∨ ∃ j, w ∈ parents c j ∧ ¬(j ∈ T ∧ Frozen c P j)

private def keep (T : Finset (Fin g)) := univ \ T

private def enumKeep (T : Finset (Fin g)) := (keep T).orderIsoOfFin rfl

private def readsKept (c : Decision n g) (T : Finset (Fin g)) (x : Table n) :=
  fun j => run c x g ((enumKeep T) j).val

private def TargetOn (c : Decision n g) (T : Finset (Fin g)) (P : Table n → Prop)
    (w : Site n g) (r : Site n (keep T).card × Bool) :=
  (∀ j, available ((enumKeep T) j).val.val w → available j.val r.1) ∧
  ∀ x, P x → onInput c x w = xor (read x (readsKept c T x) r.1) r.2

private theorem moved (T : Finset (Fin g)) (P : Table n → Prop) (i : Fin g)
    (hi : i ∉ T) : ∃ r, TargetOn c T P (node i) r := by
  let a : ↥(keep T) := ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
  let j := (enumKeep T).symm a
  have hj : enumKeep T j = a := (enumKeep T).apply_symm_apply a
  refine ⟨(node j,false),?_,?_⟩
  · intro l hl
    change j < l
    apply (enumKeep T).lt_iff_lt.mp
    rw [hj]
    exact hl
  · intro x _
    change run c x g i = xor (run c x g (enumKeep T j).val) false
    rw [hj,Bool.xor_false]

private theorem rewrite_all (hc : Ordered c) (T : Finset (Fin g)) (P : Table n → Prop)
    (ht : ∀ i ∈ T, Removable c T P i) (w : Site n g) (hw : Relevant c T P w) :
    ∃ r, TargetOn c T P w r := by
  suffices ∀ k, ∀ u : Site n g, available k u → Relevant c T P u →
      ∃ r, TargetOn c T P u r by
    exact this g w (by rcases w with a | (i|a); trivial; exact i.isLt; trivial) hw
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rintro (a | (i|u)) ha hr
    · exact ⟨(.inl a,false),fun _ _ => trivial,fun _ _ => (Bool.xor_false _).symm⟩
    · by_cases hi : i ∈ T
      · by_cases hf : Frozen c P i
        · obtain ⟨b,hb⟩ := hf
          exact ⟨(.inr (.inr ()),b),fun _ _ => trivial,fun x h => by
            change run c x g i = xor false b
            rw [hb x h,Bool.false_xor]⟩
        have hu : UnaryOn c P i := by
          rcases (ht i hi).resolve_left hf with hu|hp
          · exact hu
          · rcases hr with hr|⟨j,hj,hf⟩
            · exact (hp.1 hr).elim
            · exact (hf (hp.2 j hj)).elim
        obtain ⟨v,hv,f,hf'⟩ := hu
        have hav : available i.val v := by
          simp only [parents,mem_insert,mem_singleton] at hv
          exact hv.elim (fun e => e.symm ▸ (hc i).1) (fun e => e.symm ▸ (hc i).2)
        obtain ⟨r,har,her⟩ := ih i.val ha v hav (Or.inr ⟨i,hv,fun h => hf h.2⟩)
        by_cases eq : f false = f true
        · refine ⟨(.inr (.inr ()),f false),fun _ _ => trivial,?_⟩
          intro x hx
          change run c x g i = xor false (f false)
          rw [hf' x hx,Bool.false_xor]
          cases onInput c x v <;> simp [eq]
        refine ⟨(r.1,xor r.2 (f false)),?_,?_⟩
        · intro j hj
          apply har
          rcases v with a | (l|u)
          · trivial
          · exact lt_trans (show l.val < i.val from hav) hj
          · trivial
        · intro x hx
          have ee (b : Bool) : f b = xor b (f false) := by
            cases b <;> simp [Bool.eq_not_of_ne (Ne.symm eq)]
          change run c x g i = _
          rw [hf' x hx,ee,her x hx,Bool.xor_assoc]
      · exact moved T P i hi
    · exact ⟨(.inr (.inr ()),false), fun _ _ => trivial, fun _ _ => rfl⟩

theorem compress (hc : Ordered c) (T : Finset (Fin g)) (P : Table n → Prop)
    (ht : ∀ i ∈ T, Removable c T P i) :
    ∃ r : ℕ, r + T.card = g ∧ ∃ d : Decision n r, Ordered d ∧
      ∀ x, P x → eval d x = eval c x := by
  have aux (w : Site n g) : ∃ r, Relevant c T P w → TargetOn c T P w r := by
    by_cases h : Relevant c T P w
    · obtain ⟨r,hr⟩ := rewrite_all hc T P ht w h
      exact ⟨r,fun _ => hr⟩
    · exact ⟨(.inr (.inr ()),false),fun hh => (h hh).elim⟩
  choose t he using aux
  let lift := fun (a : Gate (Address n) g) =>
    ((t a.1).1, (t a.2.1).1,
      fun x y => a.2.2 (xor x (t a.1).2) (xor y (t a.2.1).2))
  let d : Decision n (keep T).card := (fun j => lift (c.1 (enumKeep T j).val),
    (t c.2.1).1,xor (t c.2.1).2 c.2.2)
  have ready (j) (w) (hw : w ∈ parents c (enumKeep T j).val) :
      TargetOn c T P w (t w) :=
    he w (Or.inr ⟨_,hw,fun h => (mem_sdiff.mp (enumKeep T j).property).2 h.1⟩)
  have hl (j) := ready j (c.1 (enumKeep T j).val).1 (by simp [parents])
  have hr (j) := ready j (c.1 (enumKeep T j).val).2.1 (by simp [parents])
  have hd : Ordered d := fun j =>
    ⟨(hl j).1 j (hc _).1,(hr j).1 j (hc _).2⟩
  refine ⟨(keep T).card,?_,d,hd,?_⟩
  · simpa [keep] using card_sdiff_add_card_eq_card (subset_univ T)
  intro x hx
  have runeq : run d x (keep T).card = readsKept c T x := by
    apply fixed_run hd
    intro j
    have hh := (hl j).2 x hx
    have hh' := (hr j).2 x hx
    unfold onInput at hh hh'
    change run c x g (enumKeep T j).val = _
    conv_lhs => rw [gate_eval hc,hh,hh']
  have ho := (he _ (Or.inl rfl)).2 x hx
  unfold onInput at ho
  unfold eval
  rw [runeq,ho,Bool.xor_assoc]

end
end MCSP613
