import MCSP613.Prune
import MCSP613.Lift

/-! Construct the raw row map and the exact consistency equations for
the cut. Even dependencies in side inputs are evaluated in gate order. -/
namespace MCSP613
noncomputable section
open scoped Classical
open Finset
variable {n g : ℕ} {c : Decision n g}

/-- Both constant tables are in the language. -/
theorem constant_yes (n : ℕ) (b : Bool) : Yes n (fun _ => b) := by
  let z : Wire (Fin n) n := .inr (.inr ())
  let d : Net (Fin n) n := (fun _ => (z,z,fun _ _ => false),z,b)
  exact ⟨d, fun _ => ⟨trivial,trivial⟩, funext (fun x => Bool.false_xor b)⟩

theorem output_not_raw (hc : Decides n c) (a : Address n) : c.2.1 ≠ .inl a := by
  intro h
  have hh := (hc.2 _).mpr (constant_yes n c.2.2)
  simp [eval,h,read] at hh

def rawPart (x : Table n) (w : Wire (Address n) g) := read x (fun _ => false) w
def rowsMap (c : Decision n g) (x : Table n) : Bits c :=
  Sum.elim (fun i => xor (rawPart x (c.1 i).1) (rawPart x (c.1 i).2.1))
    (fun a => x a.val)

theorem raw_add (x y : Table n) (w : Wire (Address n) g) :
    rawPart (addBits x y) w = xor (rawPart x w) (rawPart y w) := by
  rcases w with _ | (_ | _) <;> rfl

theorem rows_add (c : Decision n g) (x y : Table n) :
    rowsMap c (addBits x y) = addBits (rowsMap c x) (rowsMap c y) := by
  funext i
  rcases i with i|a
  · simp only [rowsMap,Sum.elim_inl,raw_add,addBits]
    simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  · rfl

def cutInput (c : Decision n g) (z : Bits c) : Table n :=
  fun a => if h : a ∈ direct c then z (.inr ⟨a,h⟩) else false

def replaced (c : Decision n g) (z : Bits c) : Decision n g :=
  (fun i => ((c.1 i).1,(c.1 i).2.1,
    if h : i ∈ rawXor c then fun _ _ => z (.inl ⟨i,h⟩) else (c.1 i).2.2),c.2)

def simulated (c : Decision n g) (z : Bits c) := run (replaced c z) (cutInput c z) g

def sides (c : Decision n g) (z : Bits c) : Bits c :=
  Sum.elim (fun i => (c.1 i).2.2
    (read (fun _ => false) (simulated c z) (c.1 i).1)
    (read (fun _ => false) (simulated c z) (c.1 i).2.1))
    (fun _ => false)

theorem touched_direct (i : Fin g) (hi : i ∉ rawXor c) (a : Address n)
    (ha : touches c i a) : a ∈ direct c := by
  apply mem_filter.mpr
  exact ⟨mem_univ _,i,mem_sdiff.mpr ⟨mem_univ _,fun hx =>
    hi (mem_filter.mpr ⟨hx,a,ha⟩)⟩,ha⟩

private theorem read_pin {x : Table n} {z : Bits c}
    (he : ∀ a : ↥(direct c), z (.inr a) = x a.val) (i : Fin g) (hi : i ∉ rawXor c)
    (w : Wire (Address n) g) (hw : w = (c.1 i).1 ∨ w = (c.1 i).2.1) (f : Fin g → Bool) :
    read (cutInput c z) f w = read x f w := by
  rcases w with a | (j | u)
  · have ha := touched_direct i hi a (hw.imp Eq.symm Eq.symm)
    simp only [read,cutInput,dif_pos ha,he]
  · rfl
  · rfl

theorem simulate_values (hc : Ordered c) (x : Table n) :
    simulated c (values c x) = run c x g := by
  have hd : Ordered (replaced c (values c x)) := hc
  apply fixed_run hd
  intro i
  dsimp only [replaced]
  split
  · rfl
  · next hi =>
    have he : ∀ a : ↥(direct c), values c x (.inr a) = x a.val := fun _ => rfl
    rw [read_pin he i hi _ (Or.inl rfl),read_pin he i hi _ (Or.inr rfl)]
    exact gate_eval hc x i

theorem simulation_verdict (hc : Decides n c) (x y : Table n) (h : values c x = values c y) :
    eval c x = eval c y := by
  have eq := (simulate_values hc.1 x).symm.trans
    ((congrArg (simulated c) h).trans (simulate_values hc.1 y))
  unfold eval
  rw [eq]
  rcases hw : c.2.1 with a|v
  · exact (output_not_raw hc a hw).elim
  · cases v <;> rfl

private theorem decompose_read (x : Table n) (f : Fin g → Bool) (w : Wire (Address n) g) :
    read x f w = xor (rawPart x w) (read (fun _ => false) f w) := by
  rcases w with a | (j | u) <;> simp [read, rawPart]

private theorem split_parity (op : Op) (hop : parityGate op) (a b d e : Bool) :
    op (xor a b) (xor d e) = xor (xor a d) (op b e) := by
  obtain ⟨t,ht⟩ := hop
  rw [ht,ht]
  simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

private theorem xor_value (x : Table n) (z : Bits c) (i : ↥(rawXor c)) :
    (c.1 i).2.2 (read x (simulated c z) (c.1 i).1)
      (read x (simulated c z) (c.1 i).2.1) =
      addBits (rowsMap c x) (sides c z) (.inl i) := by
  have hop := (mem_filter.mp ((mem_filter.mp i.property).1 : i.val ∈ allXor c)).2
  rw [decompose_read x _ (c.1 i).1,decompose_read x _ (c.1 i).2.1,split_parity _ hop]
  rfl

theorem consistency (hc : Ordered c) (x : Table n) (z : Bits c) :
    values c x = z ↔ z = addBits (rowsMap c x) (sides c z) := by
  constructor
  · rintro rfl
    funext j
    rcases j with i|a
    · rw [← xor_value,simulate_values hc]
      exact gate_eval hc x _
    · exact (Bool.xor_false _).symm
  intro hz
  have he : ∀ a : ↥(direct c), z (.inr a) = x a.val := by
    intro a
    exact (congrFun hz (.inr a)).trans (Bool.xor_false _)
  have hs (i) : simulated c z i =
      (if h : i ∈ rawXor c then z (.inl ⟨i,h⟩) else
      (c.1 i).2.2 (read (cutInput c z) (simulated c z) (c.1 i).1)
        (read (cutInput c z) (simulated c z) (c.1 i).2.1)) := by
    conv_lhs => unfold simulated; rw [gate_eval (c := replaced c z) hc]
    dsimp only [replaced]
    split <;> rfl
  have eq : run c x g = simulated c z := by
    apply fixed_run hc
    intro i
    conv_lhs => rw [hs i]
    split
    · next hi =>
      exact (congrFun hz (.inl ⟨i,hi⟩)).trans (xor_value x z ⟨i,hi⟩).symm
    · next hi =>
      rw [read_pin he i hi _ (Or.inl rfl), read_pin he i hi _ (Or.inr rfl)]
  funext j
  rcases j with i|a
  · change run c x g i.val = z (.inl i)
    rw [eq,hs,dif_pos i.property]
  · exact (he a).symm

end
end MCSP613
