import MCSP613.Blocking
import MCSP613.SmallYes

/-! Visibility of the other operand at an exceptional raw input.
For a close representative, XNOR needs transmission in both contexts.
For a distant representative compare the empty and singleton contexts. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {u v w d : Site n g} {i j : Fin g}
variable {s A B : Finset (Address n)} {x y z : Address n}

theorem incompatible (hc : Optimal n c) (W : Witnesses (∅ : Finset (Address n)))
    (no : SmallNo n) (hi : i ∈ corners c) (h : Sole c (.inl x) i)
    (hu : u ∈ parents c i) (hne : Sum.inl x ≠ u) (p : Walk c (.inl y) u)
    (xx : ¬ Hidden c x (node i)) (yy : ¬ Hidden c y u) : False := by
  have hxy : x ≠ y := by
    intro e; subst y
    exact hne (p.at_pin hc.1.1 h hu)
  obtain ⟨K⟩ := corner_exists hc
  obtain ⟨b,hb⟩ := x_enabled hc.1.1 K hi h hu hne
  have hx : Walk c (.inl x) (node i) := .step h (.stay _)
  have cr := (optimal_on_empty hc).1
  by_cases near : hd x y ≤ 3
  · obtain ⟨A,ha,_,_,h0,h1,h2,h3⟩ := W.contexts x y hxy near true
    have e0 := (verdict cr ha).mpr h0
    have e1 := mt (verdict cr (A := insert x A) (by simp)).mp h1
    have e2 := mt (verdict cr (A := insert y A) (by simp)).mp h2
    have e3 := (verdict cr (A := insert x (insert y A)) (by simp)).mpr (h3.mpr rfl)
    have e := through hc.1.1 p A (fun e => e2 (e.symm.trans e0))
    exact e ((hb A (through hc.1.1 hx A (fun e => e1 (e.symm.trans e0)))).trans
      (hb _ (through hc.1.1 hx (insert y A) (fun e => e2 (e.trans e3)))).symm)
  · have hbad := distant_no cr no (x := x) (y := y) (by simp) (by simp) (by omega)
    have hy := singleton_yes cr W (x := y) (by simp)
    have e := through hc.1.1 hx {y} (fun e => hbad (e.symm.trans hy))
    exact yy ((hb ∅ xx).trans (hb {y} e).symm)

theorem valid_other (hc : Optimal n c) (hx : Sum.inl x ∈ parents c i) :
    ∃ w ∈ parents c i, Sum.inl x ≠ w ∧ (∀ z : Unit, w ≠ .inr (.inr z)) := by
  have impossible (he : UnaryOn c (fun _ => True) i) : False := by
    have rem : ∀ j ∈ ({i} : Finset _), Removable c {i} (fun _ => True) j := by
      intro j hj; rw [mem_singleton.mp hj]; exact Or.inr (Or.inl he)
    obtain ⟨r,hr,d,hd,heq⟩ := compress hc.1.1 _ _ rem
    have ht := hc.2 d ⟨hd,fun t => by rw [heq t trivial]; exact hc.1.2 t⟩
    rw [card_singleton] at hr; omega
  have hne : (c.1 i).1 ≠ (c.1 i).2.1 := by
    intro he
    exact impossible ⟨(c.1 i).1,by simp [parents],fun a => (c.1 i).2.2 a a,
      fun t _ => by rw [gate_eval hc.1.1,he]; rfl⟩
  have live (w) (hw : w ∈ parents c i) (z : Unit) : w ≠ .inr (.inr z) := by
    intro e; subst w
    exact impossible (unary_pin hc.1.1 _ _ _ hw false (fun _ _ => rfl))
  simp only [parents,mem_insert,mem_singleton] at hx
  rcases hx with hx|hx
  · exact ⟨_,by simp [parents],hx.symm ▸ hne,live _ (by simp [parents])⟩
  · exact ⟨_,by simp [parents],hx.symm ▸ hne.symm,live _ (by simp [parents])⟩

variable (D : FirstMap c ∅)

def chosen (D : FirstMap c ∅) :=
  ((hiddenInputs D)ᶜ.image D.dest).erase c.2.1

theorem chosen_branch : chosen D ⊆ branches c ∅ := by
  intro u hu
  obtain ⟨hne,hw⟩ := mem_erase.mp hu
  obtain ⟨x,_,rfl⟩ := mem_image.mp hw
  have h := ends_subset D (mem_image_of_mem D.dest (show x ∈ (∅ : Finset (Address n))ᶜ by simp))
  exact (mem_insert.mp h).resolve_left hne

theorem chosen_number (hc : Optimal n c) (W : Witnesses (∅ : Finset (Address n))) (no : SmallNo n) :
    size n ≤ (chosen D).card + 7 := by
  have sub : (∅ : Finset (Address n))ᶜ.image D.dest ⊆
      insert c.2.1 (chosen D ∪ (hiddenInputs D).image D.dest) := by
    intro u hu
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    by_cases e : D.dest x = c.2.1
    · exact mem_insert.mpr (Or.inl e)
    apply mem_insert_of_mem
    by_cases hx : x ∈ hiddenInputs D
    · exact mem_union_right _ (mem_image_of_mem _ hx)
    exact mem_union_left _ (mem_erase.mpr ⟨e,mem_image_of_mem _ (mem_compl.mpr hx)⟩)
  have h := (card_le_card sub).trans (card_insert_le _ _)
  have hu := card_union_le (chosen D) ((hiddenInputs D).image D.dest)
  obtain ⟨h1,h2,_⟩ := first_counts D (optimal_on_empty hc).1 W no
  simp only [compl_empty,card_univ,address_card] at h1 h
  omega


theorem companion_branch (hc : Optimal n c) (W : Witnesses (∅ : Finset (Address n)))
    (no : SmallNo n) (hx : x ∈ exceptions c) (vis : x ∉ hiddenInputs D) :
    x ∈ (branches c ∅ \ chosen D).biUnion (companions c) := by
  obtain ⟨_,j,hj,ht,honly,_,npriv⟩ := mem_filter.mp hx
  have a := sole_raw hc.1 ht honly
  have nx : ¬ Hidden c x (D.dest x) := fun h => vis (mem_filter.mpr ⟨by simp,h⟩)
  have xx := stop_change hc.1.1 (D.endpt x (by simp)) (.step a (.stay _)) nx
  obtain ⟨w,hw,hne,hcst⟩ := valid_other hc ht
  have br : 2 ≤ degree c w := by
    by_contra hn
    have ho : w ≠ c.2.1 := by
      intro eq
      have he : 1 ≤ (consumers c w).card := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
      apply hn
      unfold degree; rw [if_pos eq]; omega
    have b := sole_of_nonstop (show ¬ Stop c w from fun h => h.elim ho hn) hw
    rcases w with y|(k|z)
    · exact xx (shared_hidden (optimal_on_empty hc).1 W no (by simp) (by simp)
        (fun he => hne (congrArg Sum.inl he)) (.step a (.stay _)) (.step b (.stay _)))
    · exact npriv ⟨k,hw,ho.symm,b.uniq⟩
    · exact hcst z rfl
  have act : w ∈ active ∅ g := by
    rcases w with y|(k|z)
    · exact mem_union_left _ (mem_image_of_mem _ (by simp : y ∈ (∅ : Finset (Address n))ᶜ))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ k))
    · exact (hcst z rfl).elim
  have unchosen : w ∉ chosen D := by
    intro hw'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_erase.mp hw').2
    have yy : ¬Hidden c y (D.dest y) := fun h => mem_compl.mp hy (mem_filter.mpr ⟨by simp,h⟩)
    exact incompatible hc W no hj a hw hne (D.route y (by simp)) xx yy
  exact mem_biUnion.mpr ⟨w,mem_sdiff.mpr ⟨mem_filter.mpr ⟨act,br⟩,unchosen⟩,
    mem_filter.mpr ⟨mem_univ _,hne,j,mem_filter.mpr ⟨mem_univ _,hw⟩,ht⟩⟩

theorem visibility_on (hc : Optimal n c) (W : Witnesses (∅ : Finset (Address n)))
    (no : SmallNo n) : VisibleSupply c := by
  obtain ⟨D⟩ := first_map (optimal_on_empty hc) W no
  refine ⟨chosen D,chosen_branch D,chosen_number D hc W no,?_⟩
  apply le_trans _ (first_counts D (optimal_on_empty hc).1 W no).2.2
  apply card_le_card
  intro x hx
  obtain ⟨he,hn⟩ := mem_sdiff.mp hx
  exact Classical.byContradiction (fun h => hn (companion_branch D hc W no he h))

theorem branch_of_small (small : ∀ n, 112 ≤ n → SmallNo n) : BranchClaim := by
  intro n g hn s rich c hc
  exact branch_on hc (witnesses_exist hn (small n hn) s rich) (small n hn)

theorem visible_of_small (small : ∀ n, 112 ≤ n → SmallNo n) : VisibilityClaim := by
  intro n g hn c hc
  exact visibility_on hc (witnesses_exist hn (small n hn) ∅ (empty_rich hn)) (small n hn)

end
end MCSP613
