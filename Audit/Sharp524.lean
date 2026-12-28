import Repair524

/-! A five-gate control for the 2q bound. The test is structural.
The example does not assume correctness for MCSP. -/
namespace Sharp524
noncomputable section
open MCSP613 Finset
open scoped Classical

def x : Address 2 := fun _ => false
def a : Address 2 := fun i => decide (i = 0)
def b : Address 2 := fun i => decide (i = 1)
def d : Address 2 := fun _ => true
def gate (i : Fin 5) : Wire (Address 2) 5 := .inr (.inl i)
def net : Decision 2 5 :=
  (fun i => if i = 0 then (.inl a,.inl b,Bool.and)
    else if i = 1 then (.inl a,.inl d,Bool.and)
    else if i = 2 then (.inl x,gate 0,xor)
    else if i = 3 then (.inl x,gate 1,xor)
    else (gate 2,gate 3,Bool.and),gate 4,false)

theorem five (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega

theorem ordered : Ordered net := by
  intro i
  rcases five i with rfl|rfl|rfl|rfl|rfl <;>
    simp [net,gate,available] <;> decide

theorem xorRows : rawXor net = {2,3} ∧ corners net = {0,1,4} := by
  have parity : parityGate xor := ⟨false,fun _ _ => (Bool.xor_false _).symm⟩
  have other : ¬parityGate Bool.and := by
    rintro ⟨v,h⟩
    cases v
    · exact (Ne.symm Bool.false_ne_true) (h true true)
    · exact Bool.false_ne_true (h false false)
  have all : allXor net = {2,3} := by
    ext i
    rcases five i with rfl|rfl|rfl|rfl|rfl <;> simp [allXor,net,parity,other]
  constructor
  · rw [rawXor,all]
    apply filter_true_of_mem
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> exact ⟨x,Or.inl rfl⟩
  · rw [corners,all]
    decide +kernel

theorem inputs : direct net = {a,b,d} := by
  ext e
  simp only [direct,xorRows.2]
  simp [touches,net,gate,eq_comm]
  tauto

theorem ab : a ≠ b := fun h => Bool.false_ne_true (congrFun h 1)
theorem ad : a ≠ d := fun h => Bool.false_ne_true (congrFun h 1)
theorem bd : b ≠ d := fun h => Bool.false_ne_true (congrFun h 0)

def p : Port net := .inl ⟨2,by rw [xorRows.1]; simp⟩
def q : Port net := .inl ⟨3,by rw [xorRows.1]; simp⟩
def A : Port net := .inr ⟨a,by rw [inputs]; simp⟩
def B : Port net := .inr ⟨b,by rw [inputs]; simp⟩
def D : Port net := .inr ⟨d,by rw [inputs]; simp⟩

theorem ports : Fintype.card (Port net) = 5 := by
  rw [port_count,M,MCSP613.p,inputs,xorRows.1]
  simp [ab,ad,bd]

theorem either (i : Port net) : i = p ∨ i = q ∨ i = A ∨ i = B ∨ i = D := by
  rcases i with ⟨i,hi⟩|⟨u,hu⟩
  · rw [xorRows.1] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rw [inputs] at hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem pq : p ≠ q := by
  intro h
  have hh := congrArg (fun r : Port net => Sum.elim (fun i => i.val.val) (fun _ => 0) r) h
  exact (by decide : (2:ℕ) ≠ 3) hh

theorem same (w : Table 2) : rowsMap net w p = rowsMap net w q := by rfl

def keep := (univ : Finset (Port net)).erase q

theorem rows : Spans net keep ∧ keep.card = size 2 ∧ Fintype.card (Port net) - keep.card = 1 := by
  have num : keep.card = 4 := by rw [keep,card_erase_of_mem (mem_univ _),card_univ,ports]
  refine ⟨?_,num,by rw [num,ports]⟩
  intro u v h
  funext i
  by_cases hi : i = q
  · rw [hi,← same u,← same v]
    exact h p (mem_erase.mpr ⟨pq,mem_univ _⟩)
  · exact h i (mem_erase.mpr ⟨hi,mem_univ _⟩)

def layout : Layout net where
  raw := fun _ => x
  other := fun i => .inr (if i = 2 then 0 else 1)
  pins := by
    intro i hi
    rw [xorRows.1] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> exact Or.inl rfl
  distinct := by simp
  unique := by
    intro i hi j hj he _
    rw [xorRows.1] at hi hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp at he ⊢

theorem sideFormula (z : Bits net) :
    sides net z p = (z A && z B) ∧ sides net z q = (z A && z D) := by
  have hg (i : Fin 5) (hi : i = 0 ∨ i = 1) : i ∉ rawXor net := by
    rw [xorRows.1]
    rcases hi with rfl|rfl <;> simp
  have first := gate_eval (c := replaced net z) ordered (cutInput net z) 0
  have second := gate_eval (c := replaced net z) ordered (cutInput net z) 1
  simp only [replaced,dif_neg (hg 0 (Or.inl rfl)),dif_neg (hg 1 (Or.inr rfl))] at first second
  change simulated net z 0 = (cutInput net z a && cutInput net z b) at first
  change simulated net z 1 = (cutInput net z a && cutInput net z d) at second
  have incl (i) (hi : i ∈ direct net) :
      cutInput net z i = z (.inr ⟨i,hi⟩) := by rw [cutInput,dif_pos hi]
  rw [incl a (by rw [inputs]; simp),incl b (by rw [inputs]; simp)] at first
  rw [incl a (by rw [inputs]; simp),incl d (by rw [inputs]; simp)] at second
  change xor false (simulated net z 0) = _ ∧ xor false (simulated net z 1) = _
  rw [Bool.false_xor,Bool.false_xor]
  exact ⟨first,second⟩


def base : Table 2 := fun u => u 0 && !(u 1)
def shift (e : Bool) : Table 2 := fun u => u 1 && (xor (u 0) e)
def z (e : Bool) := addBits (values net base) (rowsMap net (shift e))
def change (e : Bool) := addBits (sides net (values net base)) (sides net (z e))

theorem changes (e : Bool) : change e p = e ∧ change e q = !e := by
  unfold change addBits
  rw [(sideFormula _).1,(sideFormula _).2,(sideFormula _).1,(sideFormula _).2]
  cases e <;> exact ⟨rfl,rfl⟩

theorem impossible (e : Bool) : ¬∃ w, rowsMap net w = change e := by
  rintro ⟨w,hw⟩
  have h := same w
  rw [hw,(changes e).1,(changes e).2] at h
  cases e <;> contradiction

theorem unreal (e : Bool) : ¬∃ w, values net w = z e := by
  rintro ⟨w,hw⟩
  apply impossible e
  refine ⟨addBits (addBits base (shift e)) w,?_⟩
  rw [rows_add,rows_add]
  have h0 := (Repair524.consistent ordered base (values net base)).mp rfl
  have h1 := (Repair524.consistent ordered w (z e)).mp hw
  funext i
  have k := congrFun h1 i
  have j := congrFun h0 i
  change xor (values net base i) (rowsMap net (shift e) i) =
     xor (rowsMap net w i) (sides net (z e) i) at k
  change values net base i = xor (rowsMap net base i) (sides net (values net base) i) at j
  rw [j] at k
  simp only [change,addBits]
  revert k
  generalize rowsMap net base i = u
  generalize rowsMap net (shift e) i = v
  generalize rowsMap net w i = t
  generalize sides net (values net base) i = s
  generalize sides net (z e) i = r
  revert u v t s r
  decide

def valid (m : Finset (Port net)) := ∀ u v, agrees m (sides net u) (sides net v) →
    ∃ w, rowsMap net w = addBits (sides net u) (sides net v)

theorem necessary (m : Finset (Port net)) (h : valid m) : {p,q} ⊆ m := by
  have both (e : Bool) : (if e then p else q) ∈ m := by
    by_contra he
    apply impossible e
    apply h
    intro i hi
    suffices change e i = false by simpa [change,addBits] using this
    rcases either i with rfl|rfl|rfl|rfl|rfl
    · rw [(changes _).1]
      cases e <;> simp_all
    · rw [(changes _).2]
      cases e <;> simp_all
    · rfl
    · rfl
    · rfl
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact both true
  · exact both false

theorem sufficient : valid {p,q} := by
  intro u v h
  refine ⟨fun _ => false,?_⟩
  rw [rows_zero]
  funext i
  rcases either i with rfl|rfl|rfl|rfl|rfl
  · simp [addBits,h p (by simp)]
  · simp [addBits,h q (by simp)]
  · rfl
  · rfl
  · rfl

theorem sharp : Ordered net ∧ Nonempty (Layout net) ∧ Spans net keep ∧ keep.card = size 2 ∧
    Fintype.card (Port net) - keep.card = 1 ∧ valid {p,q} ∧
    (∀ m, valid m → 2 ≤ m.card) ∧ ∀ e, ¬∃ w, values net w = z e := by
  refine ⟨ordered,⟨layout⟩,rows.1,rows.2.1,rows.2.2,sufficient,fun m h => ?_,unreal⟩
  simpa [pq] using card_le_card (necessary m h)

end
end Sharp524
#check Sharp524.sharp
#print axioms Sharp524.sharp
