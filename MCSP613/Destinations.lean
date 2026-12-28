import MCSP613.Companions

/-! Geometric reduction. These are explicit propositions, with no axiom
or default implementation. The first applies only on a zero background.
The second applies only to a minimum unrestricted decision circuit. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

def CorrectOn (s : Finset (Address n)) (c : Decision n g) : Prop :=
  Ordered c ∧ ∀ t, pins s false t → (eval c t = true ↔ Yes n t)

def MinimalOn (s : Finset (Address n)) (c : Decision n g) : Prop :=
  CorrectOn s c ∧ ∀ {k : ℕ} (d : Decision n k), CorrectOn s d → g ≤ k

def BranchClaim : Prop :=
  ∀ {n g : ℕ}, 112 ≤ n → ∀ (s : Finset (Address n)), Rich s →
    ∀ (c : Decision n g), MinimalOn s c →
      (∀ x ∉ s, 1 ≤ degree c (.inl x)) ∧
      size n ≤ (branches c s).card + 3 + s.card

def VisibilityClaim : Prop :=
  ∀ {n g : ℕ}, 112 ≤ n → ∀ c : Decision n g, Optimal n c → VisibleSupply c

theorem residual_minimum {s : Finset (Address n)} (hc : CorrectOn s c) :
    ∃ k ≤ g, ∃ d : Decision n k, MinimalOn s d := by
  have h : ∃ k, ∃ d : Decision n k, CorrectOn s d := ⟨g,c,hc⟩
  obtain ⟨d,hd⟩ := Nat.find_spec h
  exact ⟨Nat.find h,Nat.find_min' h ⟨c,hc⟩,d,hd,fun e he => Nat.find_min' h ⟨e,he⟩⟩

theorem all_covered {s : Finset (Address n)} (hc : MinimalOn s c)
    (h : ∀ x ∉ s, 1 ≤ degree c (.inl x)) : Covered c s := by
  intro w hw
  rcases mem_union.mp hw with h1|h2
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h1
    exact h x (mem_compl.mp hx)
  obtain ⟨i,_,rfl⟩ := mem_image.mp h2
  by_cases ho : c.2.1 = node i
  · simp [degree,← ho]
  have hu : (consumers c (node i)).Nonempty := by
    by_contra hn
    have rem : ∀ j ∈ ({i} : Finset _), Removable c {i} (fun _ => True) j := by
      intro j hj
      rw [mem_singleton.mp hj]
      exact Or.inr (Or.inr ⟨ho,fun l hl => (hn ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩).elim⟩)
    obtain ⟨r,hr,d,hd,he⟩ := compress hc.1.1 _ _ rem
    have ht := hc.2 d ⟨hd,fun t hp => by rw [he t trivial]; exact hc.1.2 t hp⟩
    rw [card_singleton] at hr
    omega
  exact le_trans (card_pos.mpr hu) (Nat.le_add_right _ _)

theorem zero_of_branches (h : BranchClaim) (hn : 112 ≤ n) : ZeroPrice n := by
  intro s hs r d hd he
  obtain ⟨k,hk,c,hc⟩ := residual_minimum (s := s) (c := d) ⟨hd,he⟩
  obtain ⟨hr,hb⟩ := h hn s hs c hc
  have := price_of_branches s (all_covered hc hr) hb
  omega

theorem empty_rich (hn : 112 ≤ n) : Rich (∅ : Finset (Address n)) := by
  intro x y f hf
  have hout : ∃ i, i ∉ f := by
    by_contra! hall
    have : (univ : Finset (Fin n)) ⊆ f := fun i _ => hall i
    have h := card_le_card this
    simp at h
    omega
  obtain ⟨i,hi⟩ := hout
  exact ⟨i,hi,by simp⟩

theorem optimal_on_empty (hc : Optimal n c) : MinimalOn ∅ c :=
  ⟨⟨hc.1.1,fun t _ => hc.1.2 t⟩,fun d hd => hc.2 d
    ⟨hd.1,fun t => hd.2 t (by simp [pins])⟩⟩

theorem exceptions_of_branches (h : BranchClaim) (v : VisibilityClaim)
    (hn : 112 ≤ n) (hc : Optimal n c) : ExceptionBudget c := by
  have hmin := optimal_on_empty hc
  have raw := (h hn ∅ (empty_rich hn) c hmin).1
  exact budget_of_visibility (all_covered hmin raw) (v hn c hc)

end
end MCSP613
