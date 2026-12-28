import PinLedger
import GroupAudit
import MCSP613.SmallNo
import MCSP613.SmallYes

/-! A proof by removing dead sinks from the adversary's own circuit.
It does not choose a minimum circuit, inherit a layout, or use the
original branch-count, pin-account or residual-price theorems. -/
namespace ResidualAudit
noncomputable section
open MCSP613 GroupMetric PinLedger Finset
open scoped Classical
variable {n k r : ℕ} {s : Finset (Address n)} {c : Decision n k}

/-- Removal of a completely unused gate preserves every evaluation. -/
theorem trim (hc : Ordered c) (i : Fin k) (dead : degree c (node i) = 0) :
    ∃ m < k, ∃ d : Decision n m, Ordered d ∧ eval d = eval c := by
  have out : c.2.1 ≠ node i := by
    intro e
    simp [degree,e] at dead
  have none : (consumers c (node i)).card = 0 := by
    unfold degree at dead
    omega
  have rem : ∀ j ∈ ({i} : Finset _), Removable c {i} (fun _ => True) j := by
    intro j hj
    rw [mem_singleton.mp hj]
    refine Or.inr (Or.inr ⟨out,?_⟩)
    intro l hl
    have h : l ∈ consumers c (node i) := mem_filter.mpr ⟨mem_univ _,hl⟩
    rw [card_eq_zero.mp none] at h
    simp at h
  obtain ⟨m,hm,d,hd,he⟩ := compress hc _ _ rem
  rw [card_singleton] at hm
  exact ⟨m,by omega,d,hd,funext (fun t => he t trivial)⟩

theorem dead_if_uncovered (hc : CorrectOn s c) (W : Witnesses s) (no : SmallNo n)
    (gap : ¬ Covered c s) : ∃ i, degree c (node i) = 0 := by
  unfold Covered at gap
  push_neg at gap
  obtain ⟨w,hw,zero⟩ := gap
  rcases mem_union.mp hw with raw|gate
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp raw
    exact (not_le.mpr zero (first_use hc no W (mem_compl.mp hx))).elim
  · obtain ⟨i,_,rfl⟩ := mem_image.mp gate
    exact ⟨i,by omega⟩

theorem prune (hc : CorrectOn s c) (W : Witnesses s) (no : SmallNo n) :
    ∃ m ≤ k, ∃ d : Decision n m, CorrectOn s d ∧ Covered d s ∧ eval d = eval c := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases cov : Covered c s
    · exact ⟨k,le_rfl,c,hc,cov,rfl⟩
    obtain ⟨i,hi⟩ := dead_if_uncovered hc W no cov
    obtain ⟨m,hm,d,hd,e⟩ := trim hc.1 i hi
    have h : CorrectOn s d := ⟨hd,fun t ht => by rw [e]; exact hc.2 t ht⟩
    obtain ⟨u,hu,a,ha,hb,eq⟩ := ih m hm h
    exact ⟨u,hu.trans hm.le,a,ha,hb,eq.trans e⟩

theorem map_of_coverage (hc : Ordered c) (cov : Covered c s) :
    Nonempty (FirstMap c s) := by
  choose f path stop using (fun x : Address n => find_stop hc (.inl x))
  refine ⟨⟨f,fun x _ => path x,fun x hx => ?_⟩⟩
  exact (stop x).resolve_right (Nat.ne_of_gt (cov _ (raw_active hx (path x))))

/-- Count the possible output destination only once, even if it is
also a branch. -/
theorem places (D : FirstMap c s) :
    (sᶜ.image D.dest).card ≤ (branches c s).card + 1 := by
  have sub : sᶜ.image D.dest ⊆ insert c.2.1 (branches c s) := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    have free := mem_compl.mp hx
    rcases D.endpt x free with h|h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨raw_active free (D.route x free),h⟩)
  exact (card_le_card sub).trans (card_insert_le _ _)

def room (D : FirstMap c s) :=
  (branches c s).card + 1 - (sᶜ.image D.dest).card

def saved (D : FirstMap c s) := 2 - (doubles sᶜ D.dest).card

/-- All summands to the right of the main term are natural numbers.
The two subtractions use the proved bounds on images and doubles. -/
theorem slack (D : FirstMap c s) (hc : CorrectOn s c) (W : Witnesses s)
    (no : SmallNo n) (cov : Covered c s) :
    k + 4 = 2*sᶜ.card + saved D + room D + excess c s + loss c s := by
  obtain ⟨u,_,d,_⟩ := (GroupAudit.circuit_rules D hc W no).sharp_counts
  have := places D
  have := covered_balance cov
  unfold room saved
  omega

theorem zero_ledger (hc : CorrectOn s c) (W : Witnesses s) (no : SmallNo n) :
    ∃ m ≤ k, ∃ d : Decision n m, ∃ D : FirstMap d s,
      CorrectOn s d ∧ Covered d s ∧ eval d = eval c ∧
      k + 4 = 2*sᶜ.card + (k-m) + saved D + room D + excess d s + loss d s := by
  obtain ⟨m,hm,d,hd,cov,eq⟩ := prune hc W no
  obtain ⟨D⟩ := map_of_coverage hd.1 cov
  have := slack D hd W no cov
  exact ⟨m,hm,d,D,hd,cov,eq,by omega⟩

theorem zero (hc : CorrectOn s c) (W : Witnesses s) (no : SmallNo n) :
    2*sᶜ.card ≤ k + 4 := by
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := zero_ledger hc W no
  omega

/-- Equality leaves no unused gate in the candidate itself. -/
theorem covered_at_equality (hc : CorrectOn s c) (W : Witnesses s) (no : SmallNo n)
    (eq : k+4 = 2*sᶜ.card) : Covered c s := by
  by_contra h
  obtain ⟨i,hi⟩ := dead_if_uncovered hc W no h
  obtain ⟨m,hm,d,hd,e⟩ := trim hc.1 i hi
  have good : CorrectOn s d := ⟨hd,fun t ht => by rw [e]; exact hc.2 t ht⟩
  have := zero good W no
  omega

/-- For any first map on an equality network, both double destinations
are hidden and one of them must be the output wire. -/
theorem rigid (hc : CorrectOn s c) (W : Witnesses s) (no : SmallNo n)
    (eq : k+4 = 2*sᶜ.card) (D : FirstMap c s) :
    (doubles sᶜ D.dest).card = 2 ∧ (hiddenInputs D).card = 4 ∧
    c.2.1 ∈ doubles sᶜ D.dest ∧ c.2.1 ∉ branches c s ∧
    (branches c s).card + 3 = sᶜ.card ∧
    (∀ j, hits c s j = 2) ∧ (∀ w ∈ active s k, degree c w ≤ 2) := by
  have cov := covered_at_equality hc W no eq
  have R := GroupAudit.circuit_rules D hc W no
  obtain ⟨u,i,d,_⟩ := R.sharp_counts
  have := places D
  have hh := slack D hc W no cov
  unfold saved room at hh
  have count : (doubles sᶜ D.dest).card = 2 := by omega
  have full : (sᶜ.image D.dest).card = (branches c s).card + 1 := by omega
  have sub := R.double_subset
  have joint := R.joint
  have le := card_le_card sub
  have same : doubles sᶜ D.dest = (hiddenInputs D).image D.dest :=
    eq_of_subset_of_card_le sub (by omega)
  have separate : ∃ x ∈ sᶜ, D.dest x = c.2.1 ∧ c.2.1 ∉ branches c s := by
    obtain ⟨w,hw,nh⟩ := exists_mem_not_mem_of_card_lt_card
      (show (branches c s).card < (sᶜ.image D.dest).card by omega)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    have free := mem_compl.mp hx
    have he := (D.endpt x free).resolve_right
      (fun h => nh (mem_filter.mpr ⟨raw_active free (D.route x free),h⟩))
    exact ⟨x,hx,he,by rwa [← he]⟩
  obtain ⟨x,hx,out,nb⟩ := separate
  have hid : x ∈ hiddenInputs D := by
    refine mem_filter.mpr ⟨hx,?_⟩
    unfold Hidden
    rw [out]
    have e := (unmarked_yes hc).trans (singleton_yes hc W (mem_compl.mp hx)).symm
    have cancel (a b t : Bool) : xor a t = xor b t → a = b := by
      cases a <;> cases b <;> cases t <;> decide
    exact cancel _ _ c.2.2 e
  exact ⟨count,by omega,by rw [same]; exact mem_image.mpr ⟨x,hid,out⟩,nb,by omega,
    (no_loss (show loss c s = 0 by omega)).2,no_excess (by omega)⟩

end
end ResidualAudit
#check ResidualAudit.zero_ledger
#print axioms ResidualAudit.zero
#print axioms ResidualAudit.rigid
