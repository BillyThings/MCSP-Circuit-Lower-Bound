import GroupMetric
import MCSP613.Selection

/-! The new proof accepts precisely the group_counts assumptions, and
instantiates them at a genuine FirstMap without using first_counts. -/
namespace GroupAudit
noncomputable section
open MCSP613 GroupMetric Finset
open scoped Classical
variable {n g : ℕ} {β : Type} {U I : Finset (Address n)} {f : Address n → β}

theorem selection_edge (no : SmallNo n)
    (select : ∀ a ⊆ I, Set.InjOn f ↑a → Yes n (marked a))
    {x y z : Address n} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (xy : f x ≠ f y) (xz : f x ≠ f z) (yz : f y ≠ f z)
    (a : 2 ≤ hd x y) (b : 2 ≤ hd x z)
    (c : hd x y < 4) (d : hd x z < 4) (e : hd y z < 4) : hd y z = 1 := by
  have take {u v w} (hu : u ∈ I) (hv : v ∈ I) (hw : w ∈ I)
      (uv : f u ≠ f v) (uw : f u ≠ f w) (vw : f v ≠ f w) :
      Yes n (marked {u,v,w}) := by
    apply select _ (insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hw)))
    intro i hi j hj
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact fun _ => rfl | exact fun t => (uv t).elim | exact fun t => (uv t.symm).elim
            | exact fun t => (uw t).elim | exact fun t => (uw t.symm).elim
            | exact fun t => (vw t).elim | exact fun t => (vw t.symm).elim
  have pos := hd_positive (fun eq => yz (congrArg f eq))
  by_contra miss
  have types :
      (hd x y = 2 ∧ hd x z = 2 ∧ hd y z = 2) ∨
      (hd x y = 2 ∧ hd x z = 3 ∧ hd y z = 3) ∨
      (hd x z = 2 ∧ hd x y = 3 ∧ hd y z = 3) ∨
      (hd y z = 2 ∧ hd x y = 3 ∧ hd x z = 3) := by
    have := hd_parity x y
    have := hd_parity x z
    have := hd_parity y z
    have := addressParity_cases x
    have := addressParity_cases y
    have := addressParity_cases z
    omega
  rcases types with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩
  · exact no.d222 x y z p q r (take hx hy hz xy xz yz)
  · exact no.d233 x y z p q r (take hx hy hz xy xz yz)
  · exact no.d233 x z y p q (by rwa [hd_symm]) (take hx hz hy xz xy yz.symm)
  · exact no.d233 y z x p (by rwa [hd_symm]) (by rwa [hd_symm])
      (take hy hz hx yz xy.symm xz.symm)

theorem rules (no : SmallNo n) (hi : I ⊆ U)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → f x = f y → 4 ≤ hd x y ∧ x ∈ I)
    (three : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z)
    (select : ∀ a ⊆ I, Set.InjOn f ↑a → Yes n (marked a)) : Rules U I f := by
  have cross (x) (hx : x ∈ I) (y) (hy : y ∈ I) (ne : f x ≠ f y) : hd x y < 4 := by
    by_contra! h
    apply no.pair x y h
    apply select _ (insert_subset hx (singleton_subset_iff.mpr hy))
    intro i hi j hj
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      first | exact fun _ => rfl | exact fun e => (ne e).elim | exact fun e => (ne e.symm).elim
  refine ⟨hi,pair,three,cross,?_⟩
  intro x hx y hy z hz xy xz yz a b
  exact selection_edge no select hx hy hz xy xz yz a b
    (cross x hx y hy xy) (cross x hx z hz xz) (cross y hy z hz yz)

theorem strengthened [DecidableEq β] (no : SmallNo n) (hi : I ⊆ U)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → f x = f y → 4 ≤ hd x y ∧ x ∈ I)
    (three : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z)
    (select : ∀ a ⊆ I, Set.InjOn f ↑a → Yes n (marked a)) :
    U.card ≤ (U.image f).card + 2 ∧ (I.image f).card ≤ 4 ∧ I.card ≤ 5 := by
  obtain ⟨u,_,d,h,i⟩ := (rules no hi pair three select).sharp_counts
  exact ⟨by omega,h,i⟩

variable {s : Finset (Address n)} {c : Decision n g}
theorem circuit_rules (D : FirstMap c s) (hc : CorrectOn s c) (W : Witnesses s) (no : SmallNo n) :
    Rules sᶜ (hiddenInputs D) D.dest := by
  apply rules no (filter_subset _ _) _ _ (fun _ => invisible_select D hc)
  · intro x hx y hy hne he
    have px := D.route x (mem_compl.mp hx)
    have py := D.route y (mem_compl.mp hy)
    rw [← he] at py
    exact ⟨close_separate hc W (mem_compl.mp hx) (mem_compl.mp hy) hne px py,
      mem_filter.mpr ⟨hx,shared_hidden hc W no (mem_compl.mp hx) (mem_compl.mp hy) hne px py⟩⟩
  · intro x hx y hy z hz he hf
    have py := D.route y (mem_compl.mp hy)
    have pz := D.route z (mem_compl.mp hz)
    rw [← he] at py
    rw [← hf] at pz
    exact no_three hc W no (mem_compl.mp hx) (mem_compl.mp hy) (mem_compl.mp hz)
      (D.route x (mem_compl.mp hx)) py pz

theorem first_counts_five (D : FirstMap c s) (hc : CorrectOn s c) (W : Witnesses s)
    (no : SmallNo n) :
    sᶜ.card ≤ (sᶜ.image D.dest).card + 2 ∧
    ((hiddenInputs D).image D.dest).card ≤ 4 ∧ (hiddenInputs D).card ≤ 5 := by
  obtain ⟨u,_,d,h,i⟩ := (circuit_rules D hc W no).sharp_counts
  exact ⟨by omega,h,i⟩

end
end GroupAudit
#check GroupAudit.strengthened
#check GroupAudit.first_counts_five
#print axioms GroupAudit.first_counts_five
