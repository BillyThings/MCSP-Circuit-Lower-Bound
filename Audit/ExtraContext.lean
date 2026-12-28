import GroupAudit

/-! Additional result. The existence of the distance-four contexts is
an explicit assumption here. The finite search is external to Lean. -/
namespace ExtraContext
noncomputable section
open MCSP613 GroupMetric Finset
open scoped Classical
variable {n g : ℕ} {s : Finset (Address n)} {c : Decision n g}
  {x y : Address n} {d : Site n g}

/-- Two witness settings for the right pin force transmission of
the left bit at every setting of the right pin. -/
theorem transmit (f : Op) (a b u v : Bool) (ne : u ≠ v)
    (p : f a u ≠ f b u) (q : f a v ≠ f b v) :
    ∀ i j k, i ≠ j → f i k ≠ f j k := by
  have ab : a ≠ b := by rintro rfl; contradiction
  have both (i j k : Bool) (h : i ≠ j) : k = i ∨ k = j := by
    cases i <;> cases j <;> cases k <;> simp_all
  intro i j k ij
  rcases both u v k ne with rfl|rfl <;>
    rcases both a b i ab with rfl|rfl <;>
    rcases both _ _ j ab with rfl|rfl <;> first | contradiction | assumption | exact Ne.symm (by assumption)

/-- An XOR context on two distant addresses forbids a common first destination. -/
theorem separate (hc : CorrectOn s c) (W : Witnesses s) (no : SmallNo n)
    (hx : x ∉ s) (hy : y ∉ s) (far : 4 ≤ hd x y)
    (p : Walk c (.inl x) d) (q : Walk c (.inl y) d)
    (A : Finset (Address n)) (ha : Disjoint A s)
    (h0 : ¬ Yes n (marked A)) (h1 : Yes n (marked (insert x A)))
    (h2 : Yes n (marked (insert y A))) (h3 : ¬ Yes n (marked (insert x (insert y A)))) :
    False := by
  have hne : x ≠ y := by rintro rfl; simp [hd] at far
  obtain ⟨i,u,v,pu,pv,a,b,ne⟩ := meet_two hc.1 hne p q
  obtain ⟨f,hf⟩ := op_at hc.1 a.pin b.pin ne
  have px := pu.join (.step a (.stay _))
  have py := pv.join (.step b (.stay _))
  have e0 := mt (verdict hc ha).mp h0
  have e1 := (verdict hc (A := insert x A) (by simp [hx,ha])).mpr h1
  have e2 := (verdict hc (A := insert y A) (by simp [hy,ha])).mpr h2
  have e3 := mt (verdict hc (A := insert x (insert y A)) (by simp [hx,hy,ha])).mp h3
  have left := through hc.1 px A (fun e => e0 (e.trans e1))
  have right := through hc.1 px (insert y A) (fun e => e3 (e.symm.trans e2))
  have diff := through hc.1 pv A (fun e => e0 (e.trans e2))
  rw [hf,hf,← off_insert hc.1 a b ne pu A] at left
  rw [hf,hf,← off_insert hc.1 a b ne pu (insert y A),
      ← off_insert hc.1 b a ne.symm pv A,insert_comm x y,
      ← off_insert hc.1 b a ne.symm pv (insert x A)] at right
  have always := transmit f _ _ _ _ diff left right
  have bad := distant_no hc no hx hy far
  have changed := through hc.1 pu {y} (fun e => bad (e.symm.trans (singleton_yes hc W hy)))
  rw [pair_comm x y,← off_insert hc.1 b a ne.symm pv {x}] at changed
  have diff0 : onInput c (marked ∅) u ≠ onInput c (marked {x}) u := by
    rw [off_insert hc.1 b a ne.symm pv ∅]
    exact changed
  have same := shared_hidden hc W no hx hy hne px py
  unfold Hidden at same
  have off : onInput c (marked ∅) v = onInput c (marked {x}) v := off_insert hc.1 a b ne pu ∅
  rw [hf,hf,← off] at same
  exact always _ _ _ diff0 same

variable {β : Type} {U I : Finset (Address n)} {f : Address n → β}

theorem five_pair [DecidableEq β] (R : Rules U I f) (big : 5 ≤ I.card) :
    ∃ x ∈ I, ∃ y ∈ I, f x = f y ∧ hd x y = 4 := by
  obtain ⟨_,i,dm,hm,_⟩ := R.sharp_counts
  have joint := R.joint
  have many : (I.image f).card = 4 := by omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (doubles U f).card by omega)
  obtain ⟨x,hx,y,hy,ex,ey,far,_⟩ := R.far_mate ha (fun _ => false)
  have budget := R.parity_budget
  have same : addressParity x = addressParity y := by
    by_contra ne
    have mixed : a ∈ byParity I f 0 ∩ byParity I f 1 := by
      rcases addressParity_cases x with p|p
      · have q : addressParity y = 1 := by have := addressParity_cases y; omega
        exact mem_inter.mpr ⟨mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,p⟩,ex⟩,
          mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,q⟩,ey⟩⟩
      · have q : addressParity y = 0 := by have := addressParity_cases y; omega
        exact mem_inter.mpr ⟨mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,q⟩,ey⟩,
          mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,p⟩,ex⟩⟩
    have := card_pos.mpr (show (byParity I f 0 ∩ byParity I f 1).Nonempty from ⟨a,mixed⟩)
    omega
  have aux : ∃ z ∈ I, f z ≠ a ∧ addressParity z = addressParity x := by
    by_contra h
    have sub : I.image f ⊆ insert a (byParity I f (1 - addressParity x)) := by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
      by_cases eq : f z = a
      · exact mem_insert.mpr (Or.inl eq)
      have diff : addressParity z ≠ addressParity x := fun p => h ⟨z,hz,eq,p⟩
      have := addressParity_cases x
      have := addressParity_cases z
      exact mem_insert_of_mem (mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,by omega⟩,rfl⟩)
    have := (card_le_card sub).trans (card_insert_le _ _)
    have := R.two_per_parity (1 - addressParity x)
    omega
  obtain ⟨z,hz,az,pz⟩ := aux
  have r := R.short x hx z hz (by rw [ex]; exact az.symm)
  have t := R.short z hz y hy (by rwa [ey])
  have := (hd_parity x z).mpr pz.symm
  have := (hd_parity z y).mpr (pz.trans same)
  have := hd_triangle x z y
  exact ⟨x,hx,y,hy,ex.trans ey.symm,by omega⟩

def FourContexts (n : ℕ) : Prop :=
  ∀ x y : Address n, hd x y = 4 → ∃ A : Finset (Address n),
    ¬ Yes n (marked A) ∧ Yes n (marked (insert x A)) ∧
    Yes n (marked (insert y A)) ∧ ¬ Yes n (marked (insert x (insert y A)))

theorem four_if_context (D : FirstMap c ∅) (hc : CorrectOn ∅ c)
    (W : Witnesses (∅ : Finset (Address n))) (no : SmallNo n)
    (H : FourContexts n) : (hiddenInputs D).card ≤ 4 := by
  by_contra! h
  obtain ⟨x,_,y,_,same,dist⟩ := five_pair (GroupAudit.circuit_rules D hc W no) h
  obtain ⟨A,h0,h1,h2,h3⟩ := H x y dist
  have q := D.route y (by simp)
  rw [← same] at q
  exact separate hc W no (by simp) (by simp) dist.ge (D.route x (by simp)) q A
    (by simp) h0 h1 h2 h3

end
end ExtraContext
#check ExtraContext.four_if_context
#print axioms ExtraContext.four_if_context
