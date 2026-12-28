import MCSP613.GroupsMetric

/-! Step 5.18. Inputs from the circuit argument are explicit in Rules. -/
namespace GroupMetric
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n : ℕ} {β : Type} [DecidableEq β]
variable {U I : Finset (Address n)} {f : Address n → β}

def doubles (U : Finset (Address n)) (f : Address n → β) :=
  (U.image f).filter fun a => 1 < (U.filter fun x => f x = a).card

def byParity (I : Finset (Address n)) (f : Address n → β) (p : ℕ) :=
  (I.filter fun x => addressParity x = p).image f

structure Rules (U I : Finset (Address n)) (f : Address n → β) : Prop where
  sub : I ⊆ U
  share : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → f x = f y → 4 ≤ hd x y ∧ x ∈ I
  cap : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z
  short : ∀ x ∈ I, ∀ y ∈ I, f x ≠ f y → hd x y < 4
  edge : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, f x ≠ f y → f x ≠ f z → f y ≠ f z →
    2 ≤ hd x y → 2 ≤ hd x z → hd y z = 1

namespace Rules
variable (R : Rules U I f)
include R

theorem two_per_parity (p : ℕ) : (byParity I f p).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  obtain ⟨hx,px⟩ := mem_filter.mp hx
  obtain ⟨hy,py⟩ := mem_filter.mp hy
  obtain ⟨hz,pz⟩ := mem_filter.mp hz
  have lower (u v : Address n) (ne : f u ≠ f v) (eq : addressParity u = addressParity v) :
      2 ≤ hd u v := by
    have := hd_positive (fun e => ne (congrArg f e))
    have := (hd_parity u v).mpr eq
    omega
  have := R.edge x hx y hy z hz ab ac bc
    (lower x y ab (px.trans py.symm)) (lower x z ac (px.trans pz.symm))
  have := lower y z bc (py.trans pz.symm)
  omega

/-- Each mixed destination consumes one place in each class. -/
theorem parity_budget : (I.image f).card +
    (byParity I f 0 ∩ byParity I f 1).card ≤ 4 := by
  have eq : I.image f = byParity I f 0 ∪ byParity I f 1 := by
    ext a
    simp only [byParity,mem_union,mem_image,mem_filter]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rcases addressParity_cases x with h|h
      · exact Or.inl ⟨x,⟨hx,h⟩,rfl⟩
      · exact Or.inr ⟨x,⟨hx,h⟩,rfl⟩
    · rintro (⟨x,⟨h,_⟩,e⟩|⟨x,⟨h,_⟩,e⟩) <;> exact ⟨x,h,e⟩
  rw [eq, card_union_add_card_inter]
  exact Nat.add_le_add (R.two_per_parity 0) (R.two_per_parity 1)

theorem far_mate {a : β} (ha : a ∈ doubles U f) (x : Address n) :
    ∃ y ∈ I, ∃ u ∈ I, f y = a ∧ f u = a ∧ 4 ≤ hd y u ∧ 2 ≤ hd x y := by
  obtain ⟨y,hy,u,hu,ne⟩ := one_lt_card.mp (mem_filter.mp ha).2
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  obtain ⟨hu,eu⟩ := mem_filter.mp hu
  obtain ⟨far,iy⟩ := R.share y hy u hu ne (ey.trans eu.symm)
  obtain ⟨rev,iu⟩ := R.share u hu y hy ne.symm (eu.trans ey.symm)
  by_cases h : 2 ≤ hd x y
  · exact ⟨y,iy,u,iu,ey,eu,far,h⟩
  have tri := hd_triangle y x u
  rw [hd_symm y x] at tri
  exact ⟨u,iu,y,iy,eu,ey,rev,by omega⟩

theorem double_subset : doubles U f ⊆ I.image f := by
  intro a ha
  obtain ⟨y,iy,_,_,ey,_⟩ := R.far_mate ha (fun _ => false)
  exact mem_image.mpr ⟨y,iy,ey⟩

omit [DecidableEq β] in
/-- With two remote representatives, their mutual distance is one.
The mate of either representative must therefore be near x. -/
theorem forced_three {x y u z : Address n} (hx : x ∈ I) (hy : y ∈ I)
    (hu : u ∈ I) (hz : z ∈ I) (yu : f y = f u) (far : 4 ≤ hd y u)
    (xy : f x ≠ f y) (xz : f x ≠ f z) (yz : f y ≠ f z)
    (dy : 2 ≤ hd x y) (dz : 2 ≤ hd x z) : hd x y = 3 := by
  have near := R.edge x hx y hy z hz xy xz yz dy dz
  have small : hd x u < 2 := by
    by_contra! h
    have e := R.edge x hx u hu z hz (by rwa [← yu]) xz (by rwa [← yu]) h dz
    have tri := hd_triangle y z u
    rw [hd_symm z u] at tri
    omega
  have tri := hd_triangle y x u
  rw [hd_symm y x] at tri
  have := R.short x hx y hy xy
  omega

/-- The third destination is impossible even if it has only one hidden member. -/
theorem only_two {a b : β} (ha : a ∈ doubles U f) (hb : b ∈ doubles U f)
    (ne : a ≠ b) : I.image f ⊆ {a,b} := by
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  simp only [mem_insert,mem_singleton]
  by_contra! h
  obtain ⟨y,hy,u,hu,ey,eu,fy,dy⟩ := R.far_mate ha x
  obtain ⟨z,hz,v,hv,ez,ev,fz,dz⟩ := R.far_mate hb x
  have xy : f x ≠ f y := by rw [ey]; exact h.1
  have xz : f x ≠ f z := by rw [ez]; exact h.2
  have yz : f y ≠ f z := by rwa [ey,ez]
  have near := R.edge x hx y hy z hz xy xz yz dy dz
  have sy := R.forced_three hx hy hu hz (ey.trans eu.symm) fy xy xz yz dy dz
  have sz := R.forced_three hx hz hv hy (ez.trans ev.symm) fz xz xy yz.symm dz dy
  have py := hd_parity x y
  have pz := hd_parity x z
  have pq := hd_parity y z
  have := addressParity_cases x
  have := addressParity_cases y
  have := addressParity_cases z
  omega

theorem joint : (doubles U f).card ≤ 1 ∨ (I.image f).card ≤ 2 := by
  by_cases h : (doubles U f).card ≤ 1
  · exact Or.inl h
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (lt_of_not_ge h)
  exact Or.inr ((card_le_card (R.only_two ha hb ne)).trans card_le_two)

theorem two_doubles : (doubles U f).card ≤ 2 := by
  rcases R.joint with h|h
  · omega
  · exact (card_le_card R.double_subset).trans h

/-- The same doubles give the exact excess in both the free and hidden sets. -/
theorem exact_count (W : Finset (Address n)) (hI : I ⊆ W) (hU : W ⊆ U) :
    W.card = (W.image f).card + (doubles U f).card := by
  have sub : doubles U f ⊆ W.image f :=
    R.double_subset.trans (image_mono f hI)
  have per (a) (ha : a ∈ W.image f) :
      (W.filter fun x => f x = a).card = 1 + if a ∈ doubles U f then 1 else 0 := by
    obtain ⟨x,hx,ex⟩ := mem_image.mp ha
    have pos := card_pos.mpr (show (W.filter fun x => f x = a).Nonempty from
      ⟨x,mem_filter.mpr ⟨hx,ex⟩⟩)
    have upper : (W.filter fun x => f x = a).card ≤ 2 := by
      by_contra! big
      obtain ⟨p,hp,q,hq,r,hr,pq,pr,qr⟩ := two_lt_card.mp big
      obtain ⟨hp,ep⟩ := mem_filter.mp hp
      obtain ⟨hq,eq⟩ := mem_filter.mp hq
      obtain ⟨hr,er⟩ := mem_filter.mp hr
      exact (R.cap p (hU hp) q (hU hq) r (hU hr) (ep.trans eq.symm)
        (ep.trans er.symm)).elim pq (fun h => h.elim pr qr)
    by_cases ha : a ∈ doubles U f
    · obtain ⟨p,hp,q,hq,ep,eq,far,_⟩ := R.far_mate ha x
      have ne : p ≠ q := by
        rintro rfl
        simp [hd] at far
      have low := one_lt_card.mpr
        (show ∃ p ∈ W.filter (fun x => f x = a), ∃ q ∈ W.filter (fun x => f x = a), p ≠ q from
          ⟨p,mem_filter.mpr ⟨hI hp,ep⟩,q,mem_filter.mpr ⟨hI hq,eq⟩,ne⟩)
      rw [if_pos ha]
      omega
    · have low : ¬ 1 < (W.filter fun x => f x = a).card := by
        intro h
        have sub' : W.filter (fun x => f x = a) ⊆ U.filter (fun x => f x = a) := by
          intro p hp
          exact mem_filter.mpr ⟨hU (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
        exact ha (mem_filter.mpr ⟨mem_image.mpr ⟨x,hU hx,ex⟩,h.trans_le (card_le_card sub')⟩)
      rw [if_neg ha]
      omega
  calc
    W.card = ∑ a ∈ W.image f, (W.filter fun x => f x = a).card :=
      card_eq_sum_card_fiberwise (fun _ h => mem_image_of_mem f h)
    _ = ∑ a ∈ W.image f, (1 + if a ∈ doubles U f then 1 else 0 : ℕ) :=
      sum_congr rfl per
    _ = _ := by
      rw [sum_add_distrib,sum_const,sum_boole]
      have eq : (W.image f).filter (fun a => a ∈ doubles U f) = doubles U f := by
        ext a
        simp only [mem_filter]
        exact ⟨And.right,fun ha => ⟨sub ha,ha⟩⟩
      simp [eq]

theorem sharp_counts :
    U.card = (U.image f).card + (doubles U f).card ∧
    I.card = (I.image f).card + (doubles U f).card ∧
    (doubles U f).card ≤ 2 ∧ (I.image f).card ≤ 4 ∧ I.card ≤ 5 := by
  have u := R.exact_count U R.sub (Subset.refl U)
  have i := R.exact_count I (Subset.refl I) R.sub
  have h := R.parity_budget
  have d := R.two_doubles
  refine ⟨u,i,d,by omega,?_⟩
  rcases R.joint with h|h <;> omega

end Rules
end
end GroupMetric
#check GroupMetric.Rules.sharp_counts
#print axioms GroupMetric.Rules.sharp_counts
