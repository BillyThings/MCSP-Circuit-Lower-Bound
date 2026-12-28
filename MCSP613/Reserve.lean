import MCSP613.Bridge

/-! The two-block reserve and its last-coordinate property. Fixing an
arbitrary subset outside a translate always leaves a common available
flip for two endpoints, even after forbidding six coordinates. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n b : ℕ}

def flip (i : Fin n) (x : Address n) : Address n := (flipAt i (x,false)).1

def Rich (s : Finset (Address n)) : Prop :=
  ∀ (x y : Address n) (forbidden : Finset (Fin n)), forbidden.card ≤ 6 →
    ∃ i ∉ forbidden, flip i x ∉ s ∧ flip i y ∉ s

def syndrome (w : Fin n → Address b) (x : Address n) : Address b :=
  fun j => probe (x,false) (fun i => w i j)

theorem syndrome_flip (w : Fin n → Address b) (x : Address n) (i : Fin n) :
    syndrome w (flip i x) = addBits (syndrome w x) (w i) := by
  funext j
  have inj : Function.Injective signBit := by
    intro a b h
    cases a <;> cases b <;> norm_num [signBit] at h ⊢
  apply inj
  unfold addBits
  rw [sign_xor]
  exact flip_sign (fun l => w l j) i (x,false)

theorem coordinate_labels (h : 7 * (2^b)^2 ≤ n) :
    ∃ w : Fin n → Address b × Address b, ∀ a : Address b × Address b,
      ∀ f : Finset (Fin n), f.card ≤ 6 → ∃ i ∉ f, w i = a := by
  have hc : Fintype.card (Fin 7 × (Address b × Address b)) ≤ Fintype.card (Fin n) := by
    simpa [Fintype.card_prod,address_card,size,sq] using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun i => (Function.invFun e i).2,?_⟩
  intro a f hf
  have hout : ∃ k : Fin 7, e (k,a) ∉ f := by
    by_contra! hall
    have hi : Function.Injective (fun k : Fin 7 => e (k,a)) :=
      fun _ _ he => congrArg Prod.fst (e.injective he)
    have hlt := card_le_card_of_injOn (s := univ) (t := f)
      (fun k => e (k,a)) (fun k _ => hall k) hi.injOn
    simp at hlt
    omega
  obtain ⟨k,hk⟩ := hout
  refine ⟨e (k,a),hk,?_⟩
  exact congrArg Prod.snd (Function.leftInverse_invFun e.injective (k,a))

private theorem cancel_bits (x y : Address b) : addBits x (addBits x y) = y := by
  funext i
  simp [addBits,← Bool.xor_assoc]

theorem reserve_rich (h : 7 * (2^b)^2 ≤ n) :
    ∃ label : Address n → Fin (2^b) × Fin (2^b),
      ∀ s : Finset (Address n), (∃ y, ∀ x ∈ s, outside (label x) y) → Rich s := by
  obtain ⟨w,hw⟩ := coordinate_labels h
  let e : Address b ≃ Fin (2^b) := Fintype.equivFinOfCardEq (address_card b)
  let L := fun i => (w i).1
  let R := fun i => (w i).2
  refine ⟨fun x => (e (syndrome L x),e (syndrome R x)),?_⟩
  rintro s ⟨a,ha⟩ x y f hf
  obtain ⟨i,hi,hw'⟩ := hw (addBits (syndrome L x) (e.symm a.1),
    addBits (syndrome R y) (e.symm a.2)) f hf
  have el : L i = addBits (syndrome L x) (e.symm a.1) := congrArg Prod.fst hw'
  have er : R i = addBits (syndrome R y) (e.symm a.2) := congrArg Prod.snd hw'
  refine ⟨i,hi,fun hx => (ha _ hx).1 ?_,fun hy => (ha _ hy).2 ?_⟩
  · change a.1 = e (syndrome L (flip i x))
    rw [syndrome_flip,el,cancel_bits,e.apply_symm_apply]
  · change a.2 = e (syndrome R (flip i y))
    rw [syndrome_flip,er,cancel_bits,e.apply_symm_apply]

end
end MCSP613
