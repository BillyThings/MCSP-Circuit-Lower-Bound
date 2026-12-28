import FourLift520
import Supply520

/-! Step 5.20. The original supply premises and the sharpened bound.
Every charge is an actual consumer. The final inequality uses natural
numbers without a subtraction, so no truncated deficit can hide a gap. -/
namespace Budget520
noncomputable section
open MCSP613 Supply520 GroupMetric PinLedger Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

/-- For one consumer, discard the supplier and count the remaining
distinct parents. This covers either pin order and tied pins. -/
theorem per_consumer (c : Decision n g) (w : Site n g) (i : Fin g)
    (hi : i ∈ consumers c w) : ((parents c i).erase w).card ≤ 1 := by
  rw [card_erase_of_mem (mem_filter.mp hi).2]
  have := parent_card c i
  omega

theorem distinct_charges (c : Decision n g) (w : Site n g) :
    (companions c w).card ≤ (consumers c w).card := by
  let slots := (consumers c w).biUnion (fun i => (parents c i).erase w)
  have sub : ((companions c w).image (Sum.inl : Address n → Site n g)) ⊆ slots := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨_,ne,i,hi,h⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨i,hi,mem_erase.mpr ⟨ne,h⟩⟩
  have bound : slots.card ≤ ∑ _i ∈ consumers c w, 1 :=
    card_biUnion_le.trans (sum_le_sum (per_consumer c w))
  have le := (card_le_card sub).trans bound
  rw [card_image_of_injective _ Sum.inl_injective] at le
  simpa using le

theorem union_bound (c : Decision n g) (U : Finset (Site n g)) :
    (U.biUnion (companions c)).card ≤ ∑ w ∈ U, degree c w := by
  exact card_biUnion_le.trans (sum_le_sum fun w _ =>
    (distinct_charges c w).trans (Nat.le_add_right _ _))

theorem account (h : Covered c ∅) (V : Finset (Site n g)) (hv : V ⊆ branches c ∅) :
    (exceptions c).card + 2*size n + 2*V.card + excess c ∅ + 2*loss c ∅ ≤
      (exceptions c \ (branches c ∅ \ V).biUnion (companions c)).card + 2*(g+1) := by
  let U := branches c ∅ \ V
  let S := U.biUnion (companions c)
  have pin := weighted h V hv
  rw [compl_empty,card_univ,address_card] at pin
  have sub : exceptions c ⊆ (exceptions c \ S) ∪ S := by
    intro x hx
    by_cases b : x ∈ S
    · exact mem_union_right _ b
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,b⟩)
  have card := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (union_bound c U) _))
  unfold S U at card
  omega

/-- Direct stress test of the original VisibleSupply statement. -/
theorem budget_of_visibility (h : Covered c ∅) (visible : VisibleSupply c) :
    ExceptionBudget c := by
  obtain ⟨V,hV,v,miss⟩ := visible
  have := account h V hV
  have nat : (exceptions c).card + 4*size n ≤ 2*g + 24 := by omega
  have real : ((exceptions c).card : ℝ) + 4*size n ≤ 2*(g:ℝ) + 24 := by exact_mod_cast nat
  unfold ExceptionBudget
  linarith

theorem hidden_four (D : FirstMap c ∅) (hc : Decides n c) (hn : 112 ≤ n) :
    (hiddenInputs D).card ≤ 4 := by
  have no := NoProof.small_no hn
  exact ExtraContext.four_if_context D ⟨hc.1,fun t _ => hc.2 t⟩
    (witnesses_exist hn no ∅ (empty_rich hn)) no FourLift520.four_all

/-- Keep the number of hidden inputs explicit. No FourContexts argument
is needed for this part. -/
theorem retain_hidden (D : FirstMap c ∅) (hc : Optimal n c)
    (W : Witnesses (∅ : Finset (Address n))) (no : SmallNo n) :
    (exceptions c).card + 4*size n + excess c ∅ + 2*loss c ∅ ≤
      2*g + 4 + (hiddenInputs D).card := by
  have h := account (coverage hc W no) _ (taken_branches D)
  have m := missed_count D hc W no
  have k := taken_count D hc W no
  unfold missed served freeBranches at m
  omega

theorem sharp (hn : 112 ≤ n) (hc : Optimal n c) :
    (exceptions c).card + 4*size n + excess c ∅ + 2*loss c ∅ ≤ 2*g + 8 := by
  have no := NoProof.small_no hn
  have W := witnesses_exist hn no ∅ (empty_rich hn)
  obtain ⟨D⟩ := ResidualAudit.map_of_coverage hc.1.1 (coverage hc W no)
  have := hidden_four D hc.1 hn
  have := retain_hidden D hc W no
  omega

theorem twice (hn : 112 ≤ n) (hc : Optimal n c) :
    ((exceptions c).card : ℝ) ≤ 2*((g:ℝ) - 2*size n + 4) := by
  have := sharp hn hc
  have nat : (exceptions c).card + 4*size n ≤ 2*g + 8 := by omega
  have real : ((exceptions c).card:ℝ) + 4*size n ≤ 2*(g:ℝ) + 8 := by exact_mod_cast nat
  linarith

theorem tight (hn : 112 ≤ n) (hc : Optimal n c) (eq : g+4 = 2*size n) :
    exceptions c = ∅ := by
  have := sharp hn hc
  apply card_eq_zero.mp
  omega

theorem original_target : ExceptionClaim := by
  intro n g c hn hc
  have := twice hn hc
  unfold ExceptionBudget
  linarith

end
end Budget520
#check Budget520.sharp
#check Budget520.twice
#check Budget520.tight
#check Budget520.original_target
#print axioms FourCheck520.checked
#print axioms FourYes520.one_checked
#print axioms Budget520.hidden_four
#print axioms Budget520.sharp
#print axioms Budget520.original_target
