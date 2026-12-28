import MCSP613.Reserve

/-! Use both assignments of the two endpoints to the two label
components. Four copies per label pair suffice when b is positive. -/
namespace ReserveAudit
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n b : ℕ}

/-- If each endpoint needs either its first or its second component
matched, two distinct label pairs work for both endpoints at once. -/
theorem two_labels (hb : 1 ≤ b) (l r p q : Address b) :
    ∃ a d : Address b × Address b, a ≠ d ∧
      (a.1 = l ∨ a.2 = r) ∧ (a.1 = p ∨ a.2 = q) ∧
      (d.1 = l ∨ d.2 = r) ∧ (d.1 = p ∨ d.2 = q) := by
  have alt (z : Address b) : ∃ w : Address b, z ≠ w := by
    refine ⟨fun i => !(z i),?_⟩
    intro h
    have e := congrFun h ⟨0,hb⟩
    simp at e
  by_cases h : l = p
  · subst p
    obtain ⟨t,ne⟩ := alt r
    exact ⟨(l,r),(l,t),fun e => ne (congrArg Prod.snd e),
      Or.inl rfl,Or.inl rfl,Or.inl rfl,Or.inl rfl⟩
  exact ⟨(l,q),(p,r),fun e => h (congrArg Prod.fst e),
    Or.inl rfl,Or.inr rfl,Or.inr rfl,Or.inl rfl⟩

theorem four_copies (h : 4 * (2^b)^2 ≤ n) :
    ∃ w : Fin n → Address b × Address b, ∀ a d, a ≠ d →
      ∀ f : Finset (Fin n), f.card ≤ 6 → ∃ i ∉ f, w i = a ∨ w i = d := by
  have enough : Fintype.card (Fin 4 × (Address b × Address b)) ≤ Fintype.card (Fin n) := by
    simpa [Fintype.card_prod,address_card,size,sq] using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le enough
  refine ⟨fun i => (Function.invFun e i).2,?_⟩
  intro a d ne f hf
  let pick (z : Fin 4 × Bool) := e (z.1,if z.2 then d else a)
  have inj : Function.Injective pick := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have h' := e.injective eq
    cases x <;> cases y <;> simp_all only [Bool.false_eq_true,↓reduceIte,Prod.mk.injEq,
      ne,Ne.symm ne,and_false,and_true]
  have outside : ∃ z, pick z ∉ f := by
    by_contra! hall
    have le := card_le_card_of_injOn (s := univ) (t := f)
      (fun z => pick z) (fun z _ => hall z) inj.injOn
    simp [Fintype.card_prod] at le
    omega
  obtain ⟨⟨j,u⟩,hj⟩ := outside
  refine ⟨_,hj,?_⟩
  unfold pick
  dsimp only
  rw [Function.leftInverse_invFun e.injective]
  cases u <;> simp

theorem rich_four (hb : 1 ≤ b) (h : 4 * (2^b)^2 ≤ n) :
    ∃ label : Address n → Fin (2^b) × Fin (2^b),
      ∀ s : Finset (Address n), (∃ y, ∀ x ∈ s, outside (label x) y) → Rich s := by
  obtain ⟨w,hw⟩ := four_copies h
  let e : Address b ≃ Fin (2^b) := Fintype.equivFinOfCardEq (address_card b)
  let L := fun i => (w i).1
  let R := fun i => (w i).2
  let label := fun x => (e (syndrome L x),e (syndrome R x))
  refine ⟨label,?_⟩
  rintro s ⟨a,ha⟩ x y f hf
  let l := fun z => addBits (syndrome L z) (e.symm a.1)
  let r := fun z => addBits (syndrome R z) (e.symm a.2)
  obtain ⟨u,v,ne,ux,uy,vx,vy⟩ := two_labels hb (l x) (r x) (l y) (r y)
  obtain ⟨i,hi,choice⟩ := hw u v ne f hf
  have cancel (p q : Address b) : addBits p (addBits p q) = q := by
    funext j
    simp [addBits,← Bool.xor_assoc]
  have safe (z : Address n) (ok : (w i).1 = l z ∨ (w i).2 = r z) : MCSP613.flip i z ∉ s := by
    intro pin
    rcases ok with left|right
    · apply (ha _ pin).1
      change a.1 = e (syndrome L (MCSP613.flip i z))
      change L i = addBits (syndrome L z) (e.symm a.1) at left
      rw [syndrome_flip,left,cancel,e.apply_symm_apply]
    · apply (ha _ pin).2
      change a.2 = e (syndrome R (MCSP613.flip i z))
      change R i = addBits (syndrome R z) (e.symm a.2) at right
      rw [syndrome_flip,right,cancel,e.apply_symm_apply]
  refine ⟨i,hi,safe x ?_,safe y ?_⟩
  · rcases choice with h'|h' <;> rw [h'] <;> assumption
  · rcases choice with h'|h' <;> rw [h'] <;> assumption

theorem free_neighbours {s : Finset (Address n)} (rich : Rich s) (x : Address n) :
    7 ≤ (univ.filter (fun i => MCSP613.flip i x ∉ s)).card := by
  by_contra! small
  obtain ⟨i,hi,ok,_⟩ := rich x x _ (show (univ.filter (fun i => MCSP613.flip i x ∉ s)).card ≤ 6 by omega)
  exact hi (mem_filter.mpr ⟨mem_univ _,ok⟩)

/-- Non-vacuity for every eligible restriction, even at an adversarial pin set. -/
theorem many_free {s : Finset (Address n)} (rich : Rich s) : 7*size n ≤ n*sᶜ.card := by
  have fixed (i : Fin n) : (univ.filter (fun x => MCSP613.flip i x ∉ s)).card = sᶜ.card := by
    have inv : Function.Involutive (MCSP613.flip i) := by
      intro x
      exact congrArg Prod.fst (flipAt_twice i (x,false))
    have eq : (univ.filter (fun x => MCSP613.flip i x ∉ s)) = sᶜ.image (MCSP613.flip i) := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_image,mem_compl]
      exact ⟨fun h => ⟨_,h,inv x⟩,by rintro ⟨y,h,rfl⟩; rwa [inv]⟩
    rw [eq,card_image_of_injective _ inv.injective]
  calc
    _ = ∑ _x : Address n, 7 := by simp [address_card,mul_comm,size]
    _ ≤ ∑ x : Address n, (univ.filter fun i => MCSP613.flip i x ∉ s).card :=
      sum_le_sum (fun x _ => free_neighbours rich x)
    _ = ∑ x : Address n, ∑ i : Fin n, if MCSP613.flip i x ∉ s then 1 else 0 := by
      simp only [sum_boole,Nat.cast_id]
    _ = n*sᶜ.card := by
      rw [sum_comm]
      simp only [sum_boole,Nat.cast_id,fixed,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

end
end ReserveAudit
#print axioms ReserveAudit.rich_four
#print axioms ReserveAudit.many_free
