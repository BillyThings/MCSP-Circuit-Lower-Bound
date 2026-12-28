import MCSP613.Support

/-! Gate elimination for the generator. This specializes the proof from
Compress and the pin count from Branches to n address coordinates. -/
namespace MCSP613.NoProof
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ}
abbrev Gen (n g : ℕ) := Net (Fin n) g
abbrev Site (n g : ℕ) := Wire (Fin n) g
variable {c : Gen n g}
def node (i : Fin g) : Site n g := .inr (.inl i)
def parents (c : Gen n g) (i : Fin g) : Finset (Site n g) :=
  {(c.1 i).1,(c.1 i).2.1}
def onInput (c : Gen n g) (x : Address n) (w : Site n g) := read x (run c x g) w
theorem parent_card (c : Gen n g) (i : Fin g) : (parents c i).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

def Frozen (c : Gen n g) (P : Address n → Prop) (i : Fin g) :=
  ∃ b, ∀ x, P x → run c x g i = b

def UnaryOn (c : Gen n g) (P : Address n → Prop) (i : Fin g) :=
  ∃ w ∈ parents c i, ∃ f : Bool → Bool, ∀ x, P x → run c x g i = f (onInput c x w)

def PrivateTo (c : Gen n g) (T : Finset (Fin g)) (P : Address n → Prop) (i : Fin g) :=
  c.2.1 ≠ node i ∧ ∀ j, node i ∈ parents c j → j ∈ T ∧ Frozen c P j

def Removable (c : Gen n g) (T : Finset (Fin g)) (P : Address n → Prop) (i : Fin g) :=
  Frozen c P i ∨ UnaryOn c P i ∨ PrivateTo c T P i

private def Relevant (c : Gen n g) (T : Finset (Fin g)) (P : Address n → Prop)
    (w : Site n g) :=
  c.2.1 = w ∨ ∃ j, w ∈ parents c j ∧ ¬(j ∈ T ∧ Frozen c P j)

private def keep (T : Finset (Fin g)) := univ \ T

private def enumKeep (T : Finset (Fin g)) := (keep T).orderIsoOfFin rfl

private def readsKept (c : Gen n g) (T : Finset (Fin g)) (x : Address n) :=
  fun j => run c x g ((enumKeep T) j).val

private def TargetOn (c : Gen n g) (T : Finset (Fin g)) (P : Address n → Prop)
    (w : Site n g) (r : Site n (keep T).card × Bool) :=
  (∀ j, available ((enumKeep T) j).val.val w → available j.val r.1) ∧
  ∀ x, P x → onInput c x w = xor (read x (readsKept c T x) r.1) r.2

private theorem moved (T : Finset (Fin g)) (P : Address n → Prop) (i : Fin g)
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

private theorem rewrite_all (hc : Ordered c) (T : Finset (Fin g)) (P : Address n → Prop)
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

theorem compress (hc : Ordered c) (T : Finset (Fin g)) (P : Address n → Prop)
    (ht : ∀ i ∈ T, Removable c T P i) :
    ∃ r : ℕ, r + T.card = g ∧ ∃ d : Gen n r, Ordered d ∧
      ∀ x, P x → eval d x = eval c x := by
  have aux (w : Site n g) : ∃ r, Relevant c T P w → TargetOn c T P w r := by
    by_cases h : Relevant c T P w
    · obtain ⟨r,hr⟩ := rewrite_all hc T P ht w h
      exact ⟨r,fun _ => hr⟩
    · exact ⟨(.inr (.inr ()),false),fun hh => (h hh).elim⟩
  choose t he using aux
  let lift := fun (a : Gate (Fin n) g) =>
    ((t a.1).1, (t a.2.1).1,
      fun x y => a.2.2 (xor x (t a.1).2) (xor y (t a.2.1).2))
  let d : Gen n (keep T).card := (fun j => lift (c.1 (enumKeep T j).val),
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

theorem unary_pin (hc : Ordered c) (P : Address n → Prop) (w : Site n g) (i : Fin g)
    (hw : w ∈ parents c i) (b : Bool) (hb : ∀ t, P t → onInput c t w = b) :
    UnaryOn c P i := by
  simp only [parents,mem_insert,mem_singleton] at hw
  unfold onInput at hb
  rcases hw with rfl|rfl
  · refine ⟨(c.1 i).2.1,by simp [parents], (c.1 i).2.2 b,fun t ht => ?_⟩
    rw [gate_eval hc,hb t ht]; rfl
  · refine ⟨(c.1 i).1,by simp [parents],fun a => (c.1 i).2.2 a b,fun t ht => ?_⟩
    rw [gate_eval hc,hb t ht]; rfl

def consumers (c : Gen n g) (w : Site n g) :=
  univ.filter (fun j => w ∈ parents c j)

def degree (c : Gen n g) (w : Site n g) : ℕ :=
  (consumers c w).card + if w = c.2.1 then 1 else 0

theorem total_uses (c : Gen n g) (a : Finset (Site n g)) :
    ∑ w ∈ a, degree c w ≤ 2*g + 1 := by
  have sum : (∑ w ∈ a, (consumers c w).card) ≤ 2*g := by
    have eq (w : Site n g) : (consumers c w).card =
        ∑ j : Fin g, if w ∈ parents c j then 1 else 0 := by simp [consumers,sum_boole]
    simp_rw [eq]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i : Fin g, 2 := by
        apply sum_le_sum
        intro i _
        rw [sum_boole,Nat.cast_id]
        exact (card_le_card (show a.filter (fun w => w ∈ parents c i) ⊆ parents c i
          from fun _ hw => (mem_filter.mp hw).2)).trans (parent_card c i)
      _ = 2*g := by simp [mul_comm]
  unfold degree
  rw [sum_add_distrib,sum_boole,Nat.cast_id]
  apply Nat.add_le_add sum
  exact card_le_one.mpr (fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem gate_before (hc : Ordered c) {i j : Fin g} (h : node i ∈ parents c j) : i < j := by
  have e : available j.val (node (n := n) i) := by
    simp only [parents,mem_insert,mem_singleton] at h
    exact h.elim (fun eq => eq.symm ▸ (hc j).1) (fun eq => eq.symm ▸ (hc j).2)
  exact e

theorem classify (op : Op) :
    parityGate op ∨ (∃ a b, cornerOp op a b) ∨
    (∃ f : Bool → Bool, ∀ x y, op x y = f x) ∨
    (∃ f : Bool → Bool, ∀ x y, op x y = f y) := by
  let mk := fun (p q r s x y : Bool) => if x then (if y then s else r) else (if y then q else p)
  have eq : op = mk (op false false) (op false true) (op true false) (op true true) := by
    funext x y; cases x <;> cases y <;> rfl
  rw [eq]
  generalize op false false = p
  generalize op false true = q
  generalize op true false = r
  generalize op true true = s
  cases p <;> cases q <;> cases r <;> cases s <;>
    first
    | exact Or.inl ⟨false,by decide⟩
    | exact Or.inl ⟨true,by decide⟩
    | exact Or.inr (Or.inl ⟨false,false,by unfold cornerOp; decide⟩)
    | exact Or.inr (Or.inl ⟨false,true,by unfold cornerOp; decide⟩)
    | exact Or.inr (Or.inl ⟨true,false,by unfold cornerOp; decide⟩)
    | exact Or.inr (Or.inl ⟨true,true,by unfold cornerOp; decide⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨id,by decide⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨Bool.not,by decide⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨id,by decide⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨Bool.not,by decide⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨fun _ => false,by decide⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨fun _ => true,by decide⟩))


end
end MCSP613.NoProof
