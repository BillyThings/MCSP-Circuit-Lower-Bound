import Layout523

/-! Duplicate mixed raw XORs can break the grouped inequality. The shared
supplier equals a raw signal on affine samples but differs on some tables. -/
namespace Duplicates523
noncomputable section
open MCSP613 Finset
open Layout523 (slot)
open scoped Classical

def a : Address 2 := fun _ => false
def b : Address 2 := fun i => decide (i = 0)
def z : Address 2 := fun i => decide (i = 1)
def t : Address 2 := fun _ => true

theorem different : a ≠ b := fun h => Bool.false_ne_true (congrFun h 0)

def net : Decision 2 7 :=
  (fun i => if i = 0 then (.inl a, .inl b, xor)
    else if i = 1 then (slot 0,.inl z,xor)
    else if i = 5 then (slot 2,slot 3,Bool.or)
    else if i = 6 then (slot 5,slot 4,Bool.or)
    else (.inl t,slot 1,xor),slot 6,false)

theorem seven (i : Fin 7) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega

theorem ordered : Ordered net := by
  intro i
  rcases seven i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [net,slot,available] <;> decide

theorem distinct (i : Fin 7) : (net.1 i).1 ≠ (net.1 i).2.1 := by
  rcases seven i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [net,slot,different]

theorem sets : rawXor net = {0,1,2,3,4} ∧ corners net = {5,6} ∧ innerXor net = ∅ := by
  have x : parityGate xor := ⟨false,fun _ _ => (Bool.xor_false _).symm⟩
  have o : ¬parityGate Bool.or := by
    rintro ⟨v,h⟩
    cases v
    · exact (Ne.symm Bool.false_ne_true) (h true true)
    · exact Bool.false_ne_true (h false false)
  have all : allXor net = {0,1,2,3,4} := by
    ext i
    rcases seven i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [allXor,net,x,o]
  have raw : rawXor net = {0,1,2,3,4} := by
    rw [rawXor, all]
    apply filter_true_of_mem
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact ⟨a,Or.inl rfl⟩
    · exact ⟨z,Or.inr rfl⟩
    · exact ⟨t,Or.inl rfl⟩
    · exact ⟨t,Or.inl rfl⟩
    · exact ⟨t,Or.inl rfl⟩
  refine ⟨raw,?_,by rw [innerXor,raw,all,sdiff_self]; rfl⟩
  rw [corners,all]
  decide +kernel

theorem affine (s : Sample 2) : xor (xor (probe s a) (probe s b)) (probe s z) = probe s t := by
  have eq (u : Address 2) : probe s u = xor (xor (xor false (s.1 0 && u 0))
      (s.1 1 && u 1)) s.2 := by rfl
  rw [eq,eq,eq,eq]
  cases s.1 0 <;> cases s.1 1 <;> cases s.2 <;> rfl

theorem probe_alias : (∀ s, signal net 1 s = probe s t) ∧ (∃ v, run net v 7 1 ≠ v t) :=
  ⟨affine,fun u => u 0 && u 1, Bool.false_ne_true⟩

theorem variation_zero : variation (fun _ : Sample 2 => false) = 0 := by
  simp [variation,signBit,avg_const]

theorem counts : M net = 5 ∧ X net = 1 ∧ W net = 0 ∧ F net = 0 := by
  obtain ⟨r,c,f⟩ := sets
  have v0 : variation (signal net 0) = 1/2 := pair_variation a b different
  have v1 : signal net 1 = fun s => probe s t := funext affine
  have rest (i : Fin 7) (hi : 2 ≤ i.val) : variation (signal net i) = 0 := by
    have h : signal net i = fun _ => false := by
      funext s
      let u := xor (probe s t) (xor (xor (probe s a) (probe s b)) (probe s z))
      have zu : u = false := by unfold u; rw [affine,Bool.xor_self]
      rcases seven i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (by decide : ¬ 2 ≤ (0 : Fin 7).val) hi |>.elim
      · exact (by decide : ¬ 2 ≤ (1 : Fin 7).val) hi |>.elim
      · exact zu
      · exact zu
      · exact zu
      · change (u || u) = false
        rw [zu]; rfl
      · change ((u || u) || u) = false
        rw [zu]; rfl
    rw [h,variation_zero]
  refine ⟨by rw [M,r]; decide +kernel,?_,?_,by simp [F,f]⟩
  · rw [X,r]
    simp [v0,v1,raw_variation, rest 2 (by decide),rest 3 (by decide),rest 4 (by decide)]
    norm_num
  · rw [W,c]
    simp [rest 5 (by decide),rest 6 (by decide)]

theorem impossible : IsEmpty (Layout net) := by
  refine ⟨fun l => ?_⟩
  have unique (i : Fin 7) (hi : i ∈ rawXor net)
      (h1 : (net.1 i).1 = .inl t) (h2 : (net.1 i).2.1 = slot 1) :
      l.raw i = t ∧ l.other i = .inr 1 := by
    have p := l.pins i hi
    rw [h1,h2] at p
    rcases he : l.other i with x|k
    · simp [slot,partner,he] at p
    · simp [slot,partner,he] at p
      exact ⟨p.1.symm,congrArg Sum.inr p.2.symm⟩
  have m : (2:Fin 7) ∈ rawXor net := by rw [sets.1]; decide
  have m' : (3:Fin 7) ∈ rawXor net := by rw [sets.1]; decide
  obtain ⟨r,o⟩ := unique 2 m rfl rfl
  obtain ⟨r',o'⟩ := unique 3 m' rfl rfl
  exact (by decide : (2:Fin 7) ≠ 3) (l.unique _ m _ m' (o.trans o'.symm) (r.trans r'.symm))

theorem failure :
    Ordered net ∧ (∀ i, (net.1 i).1 ≠ (net.1 i).2.1) ∧
    X net + (X net + W net + (F net:ℝ)/2) < (M net:ℝ)/2 ∧ IsEmpty (Layout net) := by
  obtain ⟨m,x,w,f⟩ := counts
  have h : X net + (X net + W net + (F net:ℝ)/2) < (M net:ℝ)/2 := by
    rw [x,w,f,m]; norm_num
  exact ⟨ordered,distinct,h,impossible⟩

end
end Duplicates523
#check Duplicates523.failure
#print axioms Duplicates523.counts
