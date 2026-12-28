import MCSP613.ThreePaths
import MCSP613.Groups

/-! Simultaneous invisible marks. Take the earliest changed stop.
The single mark assigned to it would already have changed its value. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {u v w d : Site n g} {i j : Fin g}
variable {s A B : Finset (Address n)} {x y z : Address n}

structure FirstMap (c : Decision n g) (s : Finset (Address n)) where
  dest : Address n → Site n g
  route : ∀ x ∉ s, Walk c (.inl x) (dest x)
  endpt : ∀ x ∉ s, Stop c (dest x)

theorem first_map (hc : MinimalOn s c) (W : Witnesses s) (no : SmallNo n) :
    Nonempty (FirstMap c s) := by
  have cov := all_covered hc (fun _ hx => first_use hc.1 no W hx)
  choose f hf hk using (fun x : Address n => find_stop hc.1.1 (.inl x))
  refine ⟨⟨f,fun x _ => hf x,fun x hx => ?_⟩⟩
  exact (hk x).resolve_right (Nat.ne_of_gt (cov _ (raw_active hx (hf x))))

variable (D : FirstMap c s)

def hiddenInputs (D : FirstMap c s) := sᶜ.filter (fun x => Hidden c x (D.dest x))

theorem single_stable (hc : Ordered c) (hx : x ∈ hiddenInputs D) (hd : Stop c d) :
    Hidden c x d := by
  obtain ⟨hx,hhe⟩ := mem_filter.mp hx
  by_contra hn
  unfold Hidden at hn
  have route (k) (h : marked (∅ : Finset (Address n)) k ≠ marked {x} k) :
      Walk c (.inl k) (D.dest k) := by
    rw [only_insert ∅ x k h]; exact D.route _ (mem_compl.mp hx)
  obtain ⟨k,hk,h⟩ := change_trace hc D.dest route d hn
  have eq := only_insert ∅ x k hk
  subst k
  rcases h with ⟨_,p⟩|⟨_,ne⟩
  · rw [p.stop hd] at hn; exact hn hhe
  · exact ne hhe

theorem selection_stable (hc : Ordered c) (ha : A ⊆ hiddenInputs D)
    (inj : Set.InjOn D.dest ↑A) (hd : Stop c d) :
    onInput c (marked ∅) d = onInput c (marked A) d := by
  induction d using (measure (level (n := n) (g := g))).wf.induction with
  | h d ih =>
    by_contra ne
    have member (k) (hk : marked ∅ k ≠ marked A k) : k ∈ A := by
      by_contra h; exact hk (by simp [marked,h])
    have free (k) (hk : k ∈ A) : k ∉ s := mem_compl.mp (mem_filter.mp (ha hk)).1
    obtain ⟨x,hx,hh⟩ := change_trace hc D.dest (fun k hk =>
      D.route k (free k (member k hk))) d ne
    have hxa := member x hx
    rcases hh with ⟨_,p⟩|⟨lt,h⟩
    · have eq := p.stop hd
      have hs := single_stable D hc (ha hxa) hd
      unfold Hidden at hs
      rw [hs] at ne
      have other (k) (hk : marked {x} k ≠ marked A k) : k ∈ A ∧ k ≠ x := by
        by_cases e : k = x
        · subst k; exact (hk (by simp [marked,hxa])).elim
        refine ⟨?_,e⟩
        by_contra h; exact hk (by simp [marked,h,e])
      obtain ⟨y,hy,hy'⟩ := change_trace hc D.dest
        (fun k hk => D.route k (free k (other k hk).1)) d ne
      obtain ⟨hya,hne⟩ := other y hy
      rcases hy' with ⟨_,q⟩|⟨lt,h⟩
      · exact hne (inj hya hxa ((q.stop hd).symm.trans eq))
      · have hyend := D.endpt y (free y hya)
        exact h ((single_stable D hc (ha hxa) hyend).symm.trans (ih _ lt hyend))
    · exact h (ih _ lt (D.endpt x (free x hxa)))

theorem invisible_select (hc : CorrectOn s c) (ha : A ⊆ hiddenInputs D)
    (inj : Set.InjOn D.dest ↑A) : Yes n (marked A) := by
  have dis : Disjoint A s := disjoint_left.mpr fun _ h => mem_compl.mp (mem_filter.mp (ha h)).1
  apply (verdict hc dis).mp
  have he := selection_stable D hc.1 ha inj (d := c.2.1) (Or.inl rfl)
  have eq : eval c (marked ∅) = eval c (marked A) := congrArg (fun b => xor b c.2.2) he
  exact eq.symm.trans (unmarked_yes hc)

theorem first_counts (hc : CorrectOn s c) (W : Witnesses s) (no : SmallNo n) :
    sᶜ.card ≤ (sᶜ.image D.dest).card + 2 ∧
    ((hiddenInputs D).image D.dest).card ≤ 4 ∧ (hiddenInputs D).card ≤ 8 := by
  apply group_counts no _ _ _ (filter_subset _ _) _ _ (fun _ => invisible_select D hc)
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

theorem ends_subset : sᶜ.image D.dest ⊆ insert c.2.1 (branches c s) := by
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  have hx' := mem_compl.mp hx
  rcases D.endpt x hx' with e|e
  · exact mem_insert.mpr (Or.inl e)
  · exact mem_insert_of_mem (mem_filter.mpr ⟨raw_active hx' (D.route x hx'),e⟩)

theorem branch_on (hc : MinimalOn s c) (W : Witnesses s) (no : SmallNo n) :
    (∀ x ∉ s, 1 ≤ degree c (.inl x)) ∧ size n ≤ (branches c s).card + 3 + s.card := by
  obtain ⟨D⟩ := first_map hc W no
  have h := (first_counts D hc.1 W no).1
  have h' := (card_le_card (ends_subset D)).trans (card_insert_le _ _)
  have h0 := card_compl_add_card s
  rw [address_card] at h0
  exact ⟨fun _ hx => first_use hc.1 no W hx,by omega⟩

end
end MCSP613
