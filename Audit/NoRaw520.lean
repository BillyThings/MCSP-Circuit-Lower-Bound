import MCSP613

/-! A corner with a private raw input cannot take another raw input.
For every prescribed value of the other raw bit we construct a YES/NO
pair differing only at the private input. No visibility hypothesis is used. -/
namespace NoRaw520
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {i : Fin g} {x y : Address n}

theorem both_slices (W : Witnesses (∅ : Finset (Address n))) (no : SmallNo n)
    (hne : x ≠ y) (b : Bool) :
    ∃ t r : Table n, Yes n t ∧ ¬Yes n r ∧ t y = b ∧ r y = b ∧
      ∀ a, t a ≠ r a → a = x := by
  obtain ⟨z,_,far⟩ := W.far x
  let t := marked ({z} : Finset (Address n))
  let r := marked ({x,z} : Finset (Address n))
  have ht : Yes n t := W.one z
  have hr : ¬Yes n r := no.pair x z far
  have differs (a) (ha : t a ≠ r a) : a = x := only_insert _ _ _ ha
  have eq : r y = t y := by
    by_contra h
    exact hne (differs y (Ne.symm h)).symm
  by_cases hy : t y = b
  · exact ⟨t,r,ht,hr,hy,eq.trans hy,differs⟩
  have comp : opposite t y = b := by
    unfold opposite
    cases h : t y <;> cases b <;> simp_all only [Bool.not_false,Bool.not_true,not_true_eq_false]
  refine ⟨opposite t,opposite r,(yes_opposite t).mpr ht,mt (yes_opposite r).mp hr,
    comp,by simpa only [opposite,eq] using comp,?_⟩
  intro a ha
  exact differs a (fun same => ha (congrArg Bool.not same))

theorem no_raw (hc : Optimal n c) (W : Witnesses (∅ : Finset (Address n)))
    (no : SmallNo n) (hi : i ∈ corners c) (h : Sole c (.inl x) i)
    (hu : Sum.inl y ∈ parents c i) (hne : x ≠ y) : False := by
  obtain ⟨K⟩ := corner_exists hc
  obtain ⟨b,v,hv⟩ := forced_pin K hc.1.1 y i hi hu
  obtain ⟨t,r,ht,hr,hy,hy',differs⟩ := both_slices W no hne b
  have eq : eval c t = eval c r := by
    apply cut_output hc.1.1 (d := node i)
    · intro a ha
      rw [differs a ha]
      exact .step h (.stay _)
    · exact (hv t hy).trans (hv r hy').symm
  exact hr ((hc.1.2 r).mp (eq.symm.trans ((hc.1.2 t).mpr ht)))

end
end NoRaw520
#check NoRaw520.no_raw
#print axioms NoRaw520.no_raw
