import MCSP613.Selection

/-! A private raw input at a corner gate needs the opposite pin to
enable transmission whenever changing the raw input changes the verdict. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {u v w d : Site n g} {i j : Fin g}
variable {s A B : Finset (Address n)} {x y z : Address n}

theorem sole_raw (hc : Decides n c) (hx : Sum.inl x ∈ parents c i)
    (hu : ∀ j, Sum.inl x ∈ parents c j → j = i) : Sole c (.inl x) i :=
  ⟨hx,Ne.symm (output_not_raw hc x),hu⟩

theorem pin_unchanged (hc : Ordered c) (h : Sole c (.inl x) i)
    (hu : u ∈ parents c i) (hne : Sum.inl x ≠ u) (A : Finset (Address n)) :
    onInput c (marked A) u = onInput c (marked (insert x A)) u := by
  by_contra ht
  obtain ⟨a,ha,he⟩ := change_trace hc (fun _ => node i)
    (fun k hk => by rw [only_insert _ _ _ hk]; exact .step h (.stay _)) _ ht
  have e := only_insert _ _ _ ha
  subst a
  rcases he with ⟨p,_⟩|⟨lt,_⟩
  · exact hne (p.at_pin hc h hu)
  · exact (not_lt.mpr (parent_lower hc hu).le) lt

theorem x_enabled (hc : Ordered c) (K : Corners c) (hi : i ∈ corners c)
    (h : Sole c (.inl x) i) (hu : u ∈ parents c i) (hne : Sum.inl x ≠ u) :
    ∃ b, ∀ A : Finset (Address n), onInput c (marked A) (node i) ≠
      onInput c (marked (insert x A)) (node i) → onInput c (marked A) u = b := by
  have hp := h.pin
  simp only [parents,mem_insert,mem_singleton] at hp
  rcases hp with hl|hr
  · have eq : u = (c.1 i).2.1 := by
      simp only [parents,mem_insert,mem_singleton] at hu
      exact hu.resolve_left (fun e => hne (hl.trans e.symm))
    subst u
    refine ⟨K.right i,fun A ha => ?_⟩
    apply Classical.byContradiction; intro hn
    apply ha
    rw [node_eval hc,node_eval hc,← pin_unchanged hc h hu hne A]
    conv_lhs => rw [K.rule i hi]
    conv_rhs => rw [K.rule i hi]
    simp [hn]
  · have eq : u = (c.1 i).1 := by
      simp only [parents,mem_insert,mem_singleton] at hu
      exact hu.resolve_right (fun e => hne (hr.trans e.symm))
    subst u
    refine ⟨K.left i,fun A ha => ?_⟩
    apply Classical.byContradiction; intro hn
    apply ha
    rw [node_eval hc,node_eval hc,← pin_unchanged hc h hu hne A]
    conv_lhs => rw [K.rule i hi]
    conv_rhs => rw [K.rule i hi]
    simp [hn]

theorem stop_change (hc : Ordered c) (hd : Stop c d) (p : Walk c (.inl x) w)
    (h : ¬ Hidden c x d) : ¬ Hidden c x w := by
  unfold Hidden at *
  obtain ⟨a,ha,hh⟩ := change_trace hc (fun _ => w)
    (fun k hk => by rw [only_insert ∅ x k hk]; exact p) d h
  rcases hh with ⟨_,q⟩|⟨_,he⟩
  · rw [← q.stop hd]; exact h
  · exact he

end
end MCSP613
