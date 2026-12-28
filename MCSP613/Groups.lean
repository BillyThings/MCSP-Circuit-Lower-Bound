import MCSP613.GroupsMetric

/-!
Counting the first-destination groups of PNP Two Outlets, revision 27, §3.2.

Three different invisible groups meeting the same parity class would
supply an accepted (2,2,2) triple. Among three double groups there
would be one entirely even and one entirely odd. Their internal
distances force an accepted (2,3,3) triple with a member of the third.
-/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ} {β : Type}

private def selects (I : Finset (Address n)) (f : Address n → β) : Prop :=
  ∀ a ⊆ I, Set.InjOn f ↑a → Yes n (marked a)

variable {I U : Finset (Address n)} {f : Address n → β}

private theorem select_three (sel : selects I f) {x y z}
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (xy : f x ≠ f y) (xz : f x ≠ f z) (yz : f y ≠ f z) :
    Yes n (marked {x,y,z}) := by
  refine sel {x,y,z} ?_ ?_
  · exact insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  intro a ha b hb
  simp only [mem_coe,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    first | exact fun _ => rfl | exact fun h => (xy h).elim | exact fun h => (xy h.symm).elim
          | exact fun h => (xz h).elim | exact fun h => (xz h.symm).elim
          | exact fun h => (yz h).elim | exact fun h => (yz h.symm).elim

private theorem cross (no : SmallNo n) (sel : selects I f)
    {x y} (hx : x ∈ I) (hy : y ∈ I) (xy : f x ≠ f y) : hd x y < 4 := by
  by_contra! h
  apply no.pair _ _ h
  refine sel {x,y} ?_ ?_
  · exact insert_subset hx (singleton_subset_iff.mpr hy)
  intro a ha b hb
  simp only [mem_coe,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    first | exact fun _ => rfl | exact fun h => (xy h).elim | exact fun h => (xy h.symm).elim

private theorem cross_equal (no : SmallNo n) (sel : selects I f)
    {x y} (hx : x ∈ I) (hy : y ∈ I) (xy : f x ≠ f y)
    (same : addressParity x = addressParity y) : hd x y = 2 := by
  have h := cross no sel hx hy xy
  have h' := hd_positive (show x ≠ y from fun e => xy (congrArg f e))
  have hp := (hd_parity x y).mpr same
  omega

private theorem cross_unequal (no : SmallNo n) (sel : selects I f)
    {x y} (hx : x ∈ I) (hy : y ∈ I) (xy : f x ≠ f y)
    (opp : addressParity x ≠ addressParity y) (large : 2 ≤ hd x y) : hd x y = 3 := by
  have h := cross no sel hx hy xy
  have hp := mt (hd_parity x y).mp opp
  omega

variable [DecidableEq β]

private def posByParity (I : Finset (Address n)) (f : Address n → β) (p : ℕ) :=
  (I.filter fun x => addressParity x = p).image f

private theorem two_per_parity (no : SmallNo n) (sel : selects I f) (p : ℕ) :
    (posByParity I f p).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  obtain ⟨hz,ez⟩ := mem_filter.mp hz
  exact no.d222 x y z (cross_equal no sel hx hy ab (ex.trans ey.symm))
    (cross_equal no sel hx hz ac (ex.trans ez.symm))
    (cross_equal no sel hy hz bc (ey.trans ez.symm))
    (select_three sel hx hy hz ab ac bc)

private theorem four_groups (no : SmallNo n) (sel : selects I f) :
    (I.image f).card ≤ 4 := by
  have sub : I.image f ⊆ posByParity I f 0 ∪ posByParity I f 1 := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    rcases addressParity_cases x with e|e
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,e⟩))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,e⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (two_per_parity no sel 0) (two_per_parity no sel 1)))


private def doubles (U : Finset (Address n)) (f : Address n → β) :=
  (U.image f).filter fun a => 1 < (U.filter fun x => f x = a).card

private theorem point_in_double
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → f x = f y → 4 ≤ hd x y ∧ x ∈ I)
    {a : β} (ha : a ∈ doubles U f) (z : Address n) :
    ∃ x ∈ I, f x = a ∧ 2 ≤ hd z x := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (mem_filter.mp ha).2
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  obtain ⟨hfar,hxi⟩ := pair x hx y hy hxy (ex.trans ey.symm)
  by_cases h : 2 ≤ hd z x
  · exact ⟨x,hxi,ex,h⟩
  have tri := hd_triangle x z y
  rw [hd_symm x z] at tri
  exact ⟨y,(pair y hy x hx hxy.symm (ey.trans ex.symm)).2,ey,by omega⟩

private theorem no_mixed
    (no : SmallNo n) (sel : selects I f)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → f x = f y → 4 ≤ hd x y ∧ x ∈ I)
    {a b : β} (ha : a ∈ doubles U f) (hb : b ∈ doubles U f) (ab : a ≠ b)
    {x : Address n} (hx : x ∈ I) (xa : f x ≠ a) (xb : f x ≠ b)
    (he : ∀ y ∈ I, f y = a → addressParity y = addressParity x)
    (ho : ∀ z ∈ I, f z = b → addressParity z ≠ addressParity x) : False := by
  obtain ⟨z,hz,ez,xz⟩ := point_in_double pair hb x
  obtain ⟨y,hy,ey,zy⟩ := point_in_double pair ha z
  have ne₁ : f x ≠ f y := by rwa [ey]
  have ne₂ : f x ≠ f z := by rwa [ez]
  have ne₃ : f y ≠ f z := by rwa [ey,ez]
  have hye := he y hy ey
  have hzo := ho z hz ez
  rw [hd_symm] at zy
  exact no.d233 x y z (cross_equal no sel hx hy ne₁ hye.symm)
    (cross_unequal no sel hx hz ne₂ hzo.symm xz)
    (cross_unequal no sel hy hz ne₃ (by rw [hye]; exact hzo.symm) zy)
    (select_three sel hx hy hz ne₁ ne₂ ne₃)

private theorem two_doubles
    (no : SmallNo n) (sel : selects I f)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → f x = f y → 4 ≤ hd x y ∧ x ∈ I) :
    (doubles U f).card ≤ 2 := by
  by_contra! h
  have choosePure (p : ℕ) :
      ∃ a ∈ doubles U f, ∀ x ∈ I, f x = a → addressParity x ≠ p := by
    obtain ⟨a,ha,he⟩ := exists_mem_not_mem_of_card_lt_card
      ((two_per_parity no sel p).trans_lt h)
    exact ⟨a,ha,fun x hx eq hp => he (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hp⟩,eq⟩)⟩
  obtain ⟨a,ha,h0⟩ := choosePure 1
  obtain ⟨b,hb,h1⟩ := choosePure 0
  have pure0 (x) (hx : x ∈ I) (he : f x = a) : addressParity x = 0 :=
    (addressParity_cases x).resolve_right (h0 x hx he)
  have pure1 (x) (hx : x ∈ I) (he : f x = b) : addressParity x = 1 :=
    (addressParity_cases x).resolve_left (h1 x hx he)
  have ne : a ≠ b := by
    intro e
    obtain ⟨x,hx,eq,_⟩ := point_in_double pair ha (fun _ => false)
    exact h1 x hx (eq.trans e) (pure0 x hx eq)
  obtain ⟨c,hc,hne⟩ := exists_mem_not_mem_of_card_lt_card
    ((card_le_two (a := a) (b := b)).trans_lt h)
  obtain ⟨x,hx,ex,_⟩ := point_in_double pair hc (fun _ => false)
  have xa : f x ≠ a := fun e => hne (mem_insert.mpr (Or.inl (ex.symm.trans e)))
  have xb : f x ≠ b := fun e => hne (mem_insert.mpr (Or.inr
    (mem_singleton.mpr (ex.symm.trans e))))
  rcases addressParity_cases x with e|e
  · exact no_mixed no sel pair ha hb ne hx xa xb
      (fun y hy ey => (pure0 y hy ey).trans e.symm)
      (fun z hz ez => by rw [e]; exact h1 z hz ez)
  · exact no_mixed no sel pair hb ha ne.symm hx xb xa
      (fun y hy ey => (pure1 y hy ey).trans e.symm)
      (fun z hz ez => by rw [e]; exact h0 z hz ez)

private theorem at_most_two (W : Finset (Address n)) (h : W ⊆ U)
    (three : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z)
    (a : β) : (W.filter (fun x => f x = a)).card ≤ 2 := by
  by_contra! many
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp many
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  obtain ⟨hz,ez⟩ := mem_filter.mp hz
  rcases three x (h hx) y (h hy) z (h hz) (ex.trans ey.symm) (ex.trans ez.symm)
    with e|e|e
  · exact hxy e
  · exact hxz e
  · exact hyz e

theorem group_counts (no : SmallNo n) (U I : Finset (Address n)) (f : Address n → β)
    (hi : I ⊆ U)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → f x = f y → 4 ≤ hd x y ∧ x ∈ I)
    (three : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z)
    (select : ∀ a ⊆ I, Set.InjOn f ↑a → Yes n (marked a)) :
    U.card ≤ (U.image f).card + 2 ∧ (I.image f).card ≤ 4 ∧ I.card ≤ 8 := by
  have h4 := four_groups no (I := I) (f := f) select
  have h2 := two_doubles no select pair
  have cnt (W : Finset (Address n)) :
      W.card = ∑ a ∈ W.image f, (W.filter fun x => f x = a).card :=
    card_eq_sum_card_fiberwise (fun _ h => mem_image_of_mem f h)
  refine ⟨?_,h4,?_⟩
  · calc
      U.card = _ := cnt U
      _ ≤ ∑ a ∈ U.image f,
          (1 + if 1 < (U.filter fun x => f x = a).card then 1 else 0 : ℕ) := by
        apply sum_le_sum
        intro a _
        have hh := at_most_two U (Subset.refl U) three a
        split <;> omega
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,sum_boole]
        simp only [smul_eq_mul,mul_one,Nat.cast_id]
        exact Nat.add_le_add_left h2 _
  · calc
      I.card = _ := cnt I
      _ ≤ ∑ _a ∈ I.image f, 2 := sum_le_sum fun a _ => at_most_two I hi three a
      _ ≤ 8 := by simp; omega

end
end MCSP613
