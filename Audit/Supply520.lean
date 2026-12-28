import NoRaw520
import Corner520
import ResidualAudit

/-! Reserve all first destinations. Only hidden inputs alone at their
destination may escape the remaining branches. -/
namespace Supply520
noncomputable section
open MCSP613 GroupMetric Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {x y : Address n} {i : Fin g} {u : Site n g}

theorem coverage (hc : Optimal n c) (W : Witnesses (∅ : Finset (Address n)))
    (no : SmallNo n) : Covered c ∅ := by
  by_contra bad
  obtain ⟨j,hj⟩ := ResidualAudit.dead_if_uncovered (optimal_on_empty hc).1 W no bad
  obtain ⟨m,lt,d,ord,he⟩ := ResidualAudit.trim hc.1.1 j hj
  exact (not_le.mpr lt) (hc.2 d ⟨ord,fun t => by rw [he]; exact hc.1.2 t⟩)

theorem supplier (hc : Optimal n c) (W : Witnesses (∅ : Finset (Address n)))
    (no : SmallNo n) (hi : i ∈ corners c) (h : Sole c (.inl x) i)
    (np : ¬ ∃ j, exclusive c j i) :
    ∃ j : Fin g, node j ∈ parents c i ∧ node j ∈ branches c ∅ := by
  obtain ⟨w,hw,ne,live⟩ := valid_other hc h.pin
  rcases w with y|(j|o)
  · exact (NoRaw520.no_raw hc W no hi h hw (fun e => ne (congrArg Sum.inl e))).elim
  · have deg : 2 ≤ degree c (node j) := by
      by_contra small
      have nout : node j ≠ c.2.1 := by
        intro e
        have pos := card_pos.mpr (show (consumers c (node j)).Nonempty from
          ⟨i,mem_filter.mpr ⟨mem_univ _,hw⟩⟩)
        apply small
        unfold degree
        rw [if_pos e]
        omega
      have sole := sole_of_nonstop (show ¬ Stop c (node j) from fun h => h.elim nout small) hw
      exact np ⟨j,hw,nout.symm,sole.uniq⟩
    exact ⟨j,hw,mem_filter.mpr ⟨mem_union_right _
      (mem_image_of_mem _ (mem_univ j)),deg⟩⟩
  · exact (live o rfl).elim

theorem far_hidden (D : FirstMap c ∅) (hc : Optimal n c)
    (W : Witnesses (∅ : Finset (Address n))) (no : SmallNo n)
    (h : Sole c (.inl x) i) (hu : u ∈ parents c i) (ne : Sum.inl x ≠ u)
    (stop : Stop c u) (hy : y ∈ hiddenInputs D) (far : 4 ≤ hd x y) :
    ¬ Hidden c x (node i) := by
  have cr := (optimal_on_empty hc).1
  have bad := distant_no cr no (by simp) (by simp) far
  have good := singleton_yes cr W (x := y) (by simp)
  have diff := through hc.1.1 (show Walk c (.inl x) (node i) from .step h (.stay _))
    {y} (fun e => bad (e.symm.trans good))
  have pre (B : Finset (Address n)) :
      onInput c (marked B) u = onInput c (marked (insert x B)) u :=
    Corner520.upstream hc.1.1 h hu ne (fun z hz => by simp [marked,hz])
  have fixed : onInput c (marked ∅) u = onInput c (marked {y}) u :=
    single_stable D hc.1.1 hy stop
  have xy : x ≠ y := by rintro rfl; simp [hd] at far
  obtain ⟨f,ff⟩ := op_at hc.1.1 h.pin hu ne
  intro he
  unfold Hidden at he
  have pre0 : onInput c (marked ∅) u = onInput c (marked {x}) u := pre ∅
  rw [ff,ff,← pre0] at he
  apply diff
  rw [ff,ff,← pre {y},← fixed]
  simpa [onInput,MCSP613.read,marked,xy] using he

variable (D : FirstMap c ∅)
def taken : Finset (Site n g) := (univ.image D.dest).erase c.2.1
def freeBranches := branches c ∅ \ taken D
def served := (freeBranches D).biUnion (companions c)
def missed := exceptions c \ served D

theorem taken_branches : taken D ⊆ branches c ∅ := by
  intro u hu
  obtain ⟨out,hit⟩ := mem_erase.mp hu
  obtain ⟨x,_,rfl⟩ := mem_image.mp hit
  have act : D.dest x ∈ MCSP613.active ∅ g := raw_active (by simp) (D.route x (by simp))
  exact mem_filter.mpr ⟨act,(D.endpt x (by simp)).resolve_left out⟩

/-- An exception missed by all spare branches is hidden and has
no other hidden input at distance four or more. -/
theorem isolated (hc : Optimal n c) (W : Witnesses (∅ : Finset (Address n)))
    (no : SmallNo n) (hx : x ∈ missed D) :
    x ∈ hiddenInputs D ∧ ∀ y ∈ hiddenInputs D, hd x y < 4 := by
  obtain ⟨he,miss⟩ := mem_sdiff.mp hx
  obtain ⟨_,i,hi,pin,one,_,np⟩ := mem_filter.mp he
  have h : Sole c (.inl x) i := ⟨pin,Ne.symm (output_not_raw hc.1 x),one⟩
  obtain ⟨j,hu,br⟩ := supplier hc W no hi h np
  have ne : Sum.inl x ≠ node (n := n) j := by simp [node]
  have inD : node j ∈ taken D := by
    by_contra out
    exact miss (mem_biUnion.mpr ⟨node j,mem_sdiff.mpr ⟨br,out⟩,
      mem_filter.mpr ⟨mem_univ _,ne,i,mem_filter.mpr ⟨mem_univ _,hu⟩,pin⟩⟩)
  obtain ⟨y,_,ey⟩ := mem_image.mp (mem_erase.mp inD).2
  have path := D.route y (by simp)
  rw [ey] at path
  have dark : Hidden c x (node i) := by
    by_contra light
    exact Corner520.incompatible_strong hc W no hi h hu ne path light
  constructor
  · refine mem_filter.mpr ⟨by simp,?_⟩
    by_contra light
    exact stop_change hc.1.1 (D.endpt x (by simp)) (.step h (.stay _)) light dark
  · intro z hz
    by_contra! far
    exact far_hidden D hc W no h hu ne (Or.inr (mem_filter.mp br).2) hz far dark

theorem companion_branch (hc : Optimal n c) (W : Witnesses (∅ : Finset (Address n)))
    (no : SmallNo n) (hx : x ∈ exceptions c) (vis : x ∉ hiddenInputs D) :
    x ∈ (branches c ∅ \ chosen D).biUnion (companions c) := by
  have he : x ∈ served D := by
    by_contra miss
    exact vis (isolated D hc W no (mem_sdiff.mpr ⟨hx,miss⟩)).1
  obtain ⟨w,hw,h⟩ := mem_biUnion.mp he
  obtain ⟨br,nt⟩ := mem_sdiff.mp hw
  have dis : w ∉ chosen D := by
    intro k
    obtain ⟨out,hit⟩ := mem_erase.mp k
    exact nt (mem_erase.mpr ⟨out,image_mono D.dest (subset_univ _) hit⟩)
  exact mem_biUnion.mpr ⟨w,mem_sdiff.mpr ⟨br,dis⟩,h⟩

theorem full_rules (hc : Optimal n c) (W : Witnesses (∅ : Finset (Address n)))
    (no : SmallNo n) : Rules univ (hiddenInputs D) D.dest := by
  simpa only [compl_empty] using GroupAudit.circuit_rules D (optimal_on_empty hc).1 W no

/-- Every double uses two hidden inputs, neither of which can be missed. -/
theorem missed_count (hc : Optimal n c) (W : Witnesses (∅ : Finset (Address n)))
    (no : SmallNo n) :
    (missed D).card + 2*(doubles univ D.dest).card ≤ (hiddenInputs D).card := by
  have R := full_rules D hc W no
  have alone {x y} (hx : x ∈ missed D) (e : D.dest x = D.dest y) : x = y := by
    by_contra ne
    have far := (R.share x (mem_univ _) y (mem_univ _) ne e).1
    have yh := (R.share y (mem_univ _) x (mem_univ _) (Ne.symm ne) e.symm).2
    exact (not_le.mpr ((isolated D hc W no hx).2 y yh)) far
  have inj : Set.InjOn D.dest ↑(missed D) := fun _ hx _ _ e => alone hx e
  have sep : Disjoint ((missed D).image D.dest) (doubles univ D.dest) := by
    refine disjoint_left.mpr ?_
    intro a hit double
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hit
    have one : (univ.filter fun y => D.dest y = D.dest x).card ≤ 1 := by
      apply card_le_one.mpr
      intro p hp q hq
      exact (alone hx (mem_filter.mp hp).2.symm).symm.trans (alone hx (mem_filter.mp hq).2.symm)
    exact (not_lt.mpr one) (mem_filter.mp double).2
  have sub : missed D ⊆ hiddenInputs D := fun _ h => (isolated D hc W no h).1
  have le := card_le_card (union_subset (image_mono D.dest sub) R.double_subset)
  rw [card_union_of_disjoint sep,card_image_iff.mpr inj] at le
  have := R.sharp_counts.2.1
  omega

theorem taken_count (hc : Optimal n c) (W : Witnesses (∅ : Finset (Address n)))
    (no : SmallNo n) : size n ≤ (taken D).card + 1 + (doubles univ D.dest).card := by
  have eq := (full_rules D hc W no).sharp_counts.1
  rw [card_univ,address_card] at eq
  have bound : (univ.image D.dest).card ≤ (taken D).card + 1 := by
    apply le_trans _ (card_insert_le c.2.1 (taken D))
    apply card_le_card
    intro a ha
    by_cases h : a = c.2.1
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert_of_mem (mem_erase.mpr ⟨h,ha⟩)
  omega

theorem visibility : VisibilityClaim := by
  intro n g hn c hc
  have no := NoProof.small_no hn
  have W := witnesses_exist hn no ∅ (empty_rich hn)
  obtain ⟨F⟩ := ResidualAudit.map_of_coverage hc.1.1 (coverage hc W no)
  have R := (full_rules F hc W no).sharp_counts
  have := taken_count F hc W no
  have := missed_count F hc W no
  obtain ⟨_,_,_,_,_⟩ := R
  refine ⟨taken F,taken_branches F,by omega,?_⟩
  change (missed F).card ≤ 8
  omega

end
end Supply520
#check Supply520.missed_count
#print axioms Supply520.visibility
