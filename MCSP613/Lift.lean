import MCSP613.Sparse

/-!
§5.1. The formal-source vector has one bit per raw XOR and one
per raw entry with a direct nonlinear consumer. This file proves the
counting step via an explicit injection, avoiding any fractional
dimension calculation. The consistency and reconstruction properties
of the chosen cut are explicit hypotheses in Cut.
-/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

abbrev Port (c : Decision n g) := ↥(rawXor c) ⊕ ↥(direct c)
abbrev Bits (c : Decision n g) := Port c → Bool

def values (c : Decision n g) (x : Table n) : Bits c :=
  Sum.elim (fun i => run c x g i.val) (fun a => x a.val)

def addBits {α : Type} (u v : α → Bool) : α → Bool := fun i => xor (u i) (v i)
def agrees {α : Type} (s : Finset α) (u v : α → Bool) := ∀ i ∈ s, u i = v i

theorem port_count (c : Decision n g) : Fintype.card (Port c) = M c + p c := by
  simp [Port, M, p]

theorem port_variation (c : Decision n g) :
    (∑ i : Port c, variation (fun s => values c (probe s) i)) = J c := by
  rw [Fintype.sum_sum_type]
  change (∑ i : ↥(rawXor c), variation (signal c i.val)) +
    (∑ i : ↥(direct c), variation (fun s => probe s i.val)) = _
  simp only [raw_variation, sum_const, card_univ, Fintype.card_coe,nsmul_eq_mul]
  rw [show (∑ i : ↥(rawXor c), variation (signal c i.val)) = X c from
    Finset.sum_attach (rawXor c) (fun i => variation (signal c i))]
  unfold J p
  ring

/-- A is the binary row map. The side function includes signs.
The last field expresses that changes away from the marked rows can
be absorbed by changing the raw inputs. For a lone anchor this is
done by toggling its entire connected component. -/
structure Cut (c : Decision n g) where
  A : Table n → Bits c
  additive : ∀ x y, A (addBits x y) = addBits (A x) (A y)
  side : Bits c → Bits c
  consistent : ∀ x z, values c x = z ↔ z = addBits (A x) (side z)
  verdict : ∀ x y, values c x = values c y → eval c x = eval c y
  rows : Finset (Port c)
  rows_le : rows.card ≤ size n
  spans : ∀ x y, agrees rows (A x) (A y) → A x = A y
  marks : Finset (Port c)
  marks_le : marks.card ≤ 2 * (Fintype.card (Port c) - rows.card)
  repair : ∀ z z', agrees marks (side z) (side z') →
    ∃ w, A w = addBits (side z) (side z')

def Cut.q (d : Cut c) := Fintype.card (Port c) - d.rows.card

theorem Cut.q_eq (d : Cut c) : d.rows.card + d.q = M c + p c := by
  have h := card_le_univ d.rows
  rw [← port_count]
  unfold Cut.q; omega

/-- What reaching a set of formal sources must guarantee. It is enough
to force the marks and acceptance, with the other formal bits arbitrary. -/
def Forces (d : Cut c) (t : Table n) (s : Finset (Port c)) : Prop :=
  ∀ z, agrees s z (values c t) →
    agrees d.marks (d.side (values c t)) (d.side z) ∧
    ∀ u, values c u = z → eval c u = true

private theorem bit_identity (a b f e : Bool) :
    xor (xor a b) f = xor (xor (xor a f) (xor b e)) e := by
  revert a b f e; decide

/-- For each raw displacement y invisible on s, record a YES table
u with exactly the predicted formal vector. The correction depends
only on that vector, so the map is injective on these displacements. -/
theorem lift_count (hc : Decides n c) (d : Cut c) (t : Table n)
    (s : Finset (Port c))
    (force : ∀ y, (∀ i ∈ s, d.A y i = false) →
      let z := addBits (values c t) (d.A y)
      agrees d.marks (d.side (values c t)) (d.side z) ∧
      ∀ u, values c u = z → eval c u = true) :
    size n ≤ s.card + desc n := by
  let key := fun x : Table n => fun i : ↥s => d.A x i.val
  let rep := Function.invFun key
  let disp := fun x => addBits x (rep (key x))
  have zero (x) (i) (hi : i ∈ s) : d.A (disp x) i = false := by
    have eq : key (rep (key x)) = key x := Function.invFun_eq ⟨x,rfl⟩
    have h : d.A (rep (key x)) i = d.A x i := congrFun eq ⟨i,hi⟩
    simp [disp, d.additive, addBits, h]
  let z := fun x => addBits (values c t) (d.A (disp x))
  let correction := fun v : Bits c => Function.invFun d.A
    (addBits (d.side (values c t)) (d.side v))
  let u := fun x => addBits (addBits t (disp x)) (correction (z x))
  have lift (x) : values c (u x) = z x := by
    have h : d.A (correction (z x)) = addBits (d.side (values c t)) (d.side (z x)) :=
      Function.invFun_eq (d.repair _ _ (force (disp x) (zero x)).1)
    apply (d.consistent _ _).mpr
    dsimp only [u]
    rw [d.additive,d.additive,h]
    have eq := (d.consistent t (values c t)).mp rfl
    funext i
    change xor (values c t i) (d.A (disp x) i) = _
    conv_lhs => rw [congrFun eq i]
    exact bit_identity _ _ _ _
  have hy (x) : Yes n (u x) := (hc.2 _).mp ((force (disp x) (zero x)).2 _ (lift x))
  let enc := fun x => (key x, (⟨u x,hy x⟩ : {y : Table n // Yes n y}))
  have inj : Function.Injective enc := by
    intro x y eq
    have keyeq : key x = key y := congrArg Prod.fst eq
    have eu : u x = u y := congrArg (fun b => b.2.val) eq
    have zeq : z x = z y := by rw [← lift, ← lift, eu]
    dsimp only [u,disp] at eu
    rw [zeq,keyeq] at eu
    funext i
    have h := congrFun eu i
    simp only [addBits] at h
    simpa using h
  refine count_bits (κ := ↥s → Bool) ?_ ⟨enc,inj⟩
  simp [Fintype.card_fun]

theorem rank_count (hc : Decides n c) (d : Cut c) : size n ≤ d.rows.card + desc n := by
  let t := probe ((fun _ : Fin n => false),false)
  apply lift_count hc d t
  intro y hy
  have h0 : d.A (fun _ => false) = fun _ => false := by
    have h := d.additive y y
    have e : addBits y y = fun _ => false := by funext; simp [addBits]
    rw [e] at h
    rw [h]
    funext; simp [addBits]
  have hA : d.A y = (fun _ => false) := by
    apply Eq.trans _ h0
    apply d.spans
    rw [h0]
    exact hy
  have eq : addBits (values c t) (d.A y) = values c t := by
    rw [hA]; funext; simp [addBits]
  dsimp only
  rw [eq]
  exact ⟨fun _ _ => rfl,fun u hu => (d.verdict u t hu).trans ((hc.2 t).mpr (probe_yes _))⟩

theorem reached_count (hc : Decides n c) (d : Cut c) (t : Table n)
    (s : Finset (Port c)) (hf : Forces d t s) : size n ≤ s.card + desc n := by
  apply lift_count hc d t
  intro y hy
  apply hf
  intro i hi
  simp [addBits,hy i hi]

end
end MCSP613
