import MCSP613.Packing

/-! Step 5.22. Every candidate receives one of seven colors. Remove
only the chosen candidate, color the smaller set, then extend the coloring.
Each color class is simultaneously disjoint. -/
namespace Color522
open MCSP613 Finset
variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- The closed neighborhood counts the chosen candidate itself, so at
most k - 1 colors can be forbidden on reinsertion. -/
theorem colorAt {k : ℕ} (hk : 0 < k) (s : Finset α) (a : α → Finset β)
    (h : ∀ u ⊆ s, u.Nonempty → ∃ i ∈ u,
      (u.filter (fun j => j = i ∨ ¬ Disjoint (a i) (a j))).card ≤ k) :
    ∃ f : α → Fin k, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x = f y → Disjoint (a x) (a y) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,hdegree⟩ := h s (Subset.refl s) hs
      obtain ⟨f,hf⟩ := ih (s.erase i) (erase_ssubset hi)
        (fun u hu => h u (hu.trans (erase_subset i s)))
      let closed := s.filter (fun j => j = i ∨ ¬ Disjoint (a i) (a j))
      have mem : i ∈ closed := mem_filter.mpr ⟨hi,Or.inl rfl⟩
      have small : ((closed.erase i).image f).card < k := by
        apply lt_of_le_of_lt card_image_le
        rw [card_erase_of_mem mem]
        change closed.card ≤ k at hdegree
        omega
      obtain ⟨b,hb⟩ : ∃ b : Fin k, b ∉ (closed.erase i).image f := by
        by_contra! hall
        have full := card_le_card (show univ ⊆ (closed.erase i).image f from fun j _ => hall j)
        rw [card_univ,Fintype.card_fin] at full
        exact (Nat.not_le_of_lt small) full
      have free (j) (hj : j ∈ s) (ne : j ≠ i) (eq : f j = b) : Disjoint (a i) (a j) := by
        by_contra touch
        exact hb (mem_image.mpr ⟨j,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hj,Or.inr touch⟩⟩,eq⟩)
      refine ⟨fun x => if x = i then b else f x,?_⟩
      intro x hx y hy ne eq
      by_cases ex : x = i
      · subst x
        apply free y hy ne.symm
        simpa [ne.symm] using eq.symm
      by_cases ey : y = i
      · subst y
        exact (free x hx ex (by simpa [ex] using eq)).symm
      exact hf x (mem_erase.mpr ⟨ex,hx⟩) y (mem_erase.mpr ⟨ey,hy⟩) ne
        (by simpa [ex,ey] using eq)
    · exact ⟨fun _ => ⟨0,hk⟩,fun x hx => (hs ⟨x,hx⟩).elim⟩

theorem colorN (s : Finset α) (a : α → Finset β) (m : ℕ) (hm : 0 < m)
    (h : ∀ u ⊆ s, u.Nonempty → ∃ i ∈ u,
      (u.filter (fun j => j = i ∨ ¬ Disjoint (a i) (a j))).card ≤ m) :
    ∃ f : α → Fin m, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x = f y → Disjoint (a x) (a y) :=
  colorAt hm s a h

theorem color (s : Finset α) (a : α → Finset β) (h : Peelable s a) :
    ∃ f : α → Fin 7, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x = f y → Disjoint (a x) (a y) :=
  colorN s a 7 (by decide) h

omit [DecidableEq α] in
/-- One class has size at least the average over all colors, including
empty classes. No divisibility assumption is needed. -/
theorem largest {γ : Type} [Fintype γ] [Nonempty γ] [DecidableEq γ]
    (s : Finset α) (f : α → γ) :
    ∃ b : γ, s.card ≤ Fintype.card γ * (s.filter (fun x => f x = b)).card := by
  obtain ⟨b,_,heavy⟩ := exists_max_image univ (fun b : γ => (s.filter (fun x => f x = b)).card)
    univ_nonempty
  refine ⟨b,?_⟩
  have count := card_le_mul_card_image_of_maps_to (s := s) (f := f) (t := univ)
    (fun _ _ => mem_univ _) _ heavy
  rwa [card_univ, Nat.mul_comm] at count

theorem pack (s : Finset α) (a : α → Finset β) (h : Peelable s a) :
    ∃ t ⊆ s, Separate t a ∧ s.card ≤ 7 * t.card := by
  obtain ⟨f,hf⟩ := color s a h
  obtain ⟨b,hb⟩ := largest s f
  rw [Fintype.card_fin] at hb
  refine ⟨_,filter_subset _ _,?_,hb⟩
  intro x hx y hy ne
  obtain ⟨xs,xe⟩ := mem_filter.mp hx
  obtain ⟨ys,ye⟩ := mem_filter.mp hy
  exact hf x xs y ys ne (xe.trans ye.symm)

end Color522
#check Color522.colorN
#check Color522.color
#check Color522.largest
#check Color522.pack
#print axioms Color522.pack
