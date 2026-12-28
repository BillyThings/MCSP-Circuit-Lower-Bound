import MCSP613.Branches

/-! Step 5.19. Exact use counts, including unordered and padded networks.
No minimum-circuit principle or original pin estimates are used. -/
namespace PinLedger
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n k : ℕ} {c : Decision n k} {s : Finset (Address n)}

def hits (c : Decision n k) (s : Finset (Address n)) (j : Fin k) :=
  ((active s k).filter fun w => w ∈ parents c j).card

def loss (c : Decision n k) (s : Finset (Address n)) :=
  (∑ j : Fin k, (2 - hits c s j)) + if c.2.1 ∈ active s k then 0 else 1

def excess (c : Decision n k) (s : Finset (Address n)) :=
  ∑ w ∈ active s k, (degree c w - 2)

def unused (c : Decision n k) (s : Finset (Address n)) :=
  ((active s k).filter fun w => degree c w = 0).card

theorem hits_le (c : Decision n k) (s : Finset (Address n)) (j : Fin k) :
    hits c s j ≤ 2 := by
  exact (card_le_card (show (active s k).filter (fun w => w ∈ parents c j) ⊆ parents c j
    from fun _ h => (mem_filter.mp h).2)).trans (parent_card c j)

theorem active_size (s : Finset (Address n)) (k : ℕ) :
    (active s k).card = sᶜ.card + k := by
  have inj : Function.Injective (node (n := n) (g := k)) := by
    intro i j h; simpa [node] using h
  have dis : Disjoint (sᶜ.image (Sum.inl : Address n → Site n k))
      (univ.image (node (n := n))) := by
    rw [disjoint_left]
    intro w hw hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    obtain ⟨i,_,e⟩ := mem_image.mp hv
    cases e
  rw [active,card_union_of_disjoint dis,card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ inj,card_univ,Fintype.card_fin]

/-- A repeated active pin contributes one distinct consumer.
A non-active source contributes none. -/
theorem capacity (c : Decision n k) (s : Finset (Address n)) :
    (∑ w ∈ active s k, degree c w) + loss c s = 2*k + 1 := by
  have uses : (∑ w ∈ active s k, (consumers c w).card) =
      ∑ j : Fin k, hits c s j := by
    have eq (w : Site n k) : (consumers c w).card =
        ∑ j : Fin k, if w ∈ parents c j then 1 else 0 := by simp [consumers,sum_boole]
    simp_rw [eq]
    rw [sum_comm]
    simp only [hits,sum_boole,Nat.cast_id]
  have sum : (∑ j : Fin k, hits c s j) + (∑ j : Fin k, (2 - hits c s j)) = 2*k := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ : Fin k, 2 := by
        apply sum_congr rfl
        intro j _
        have := hits_le c s j
        omega
      _ = _ := by simp [Nat.mul_comm]
  have out : (∑ w ∈ active s k, if w = c.2.1 then 1 else 0 : ℕ) =
      if c.2.1 ∈ active s k then 1 else 0 := by simp
  unfold degree loss
  rw [sum_add_distrib,uses,out]
  split <;> omega

theorem demand (c : Decision n k) (s : Finset (Address n)) :
    (∑ w ∈ active s k, degree c w) + unused c s =
      sᶜ.card + k + (branches c s).card + excess c s := by
  have per (w : Site n k) :
      degree c w + (if degree c w = 0 then 1 else 0) =
        1 + (if 2 ≤ degree c w then 1 else 0) + (degree c w - 2) := by
    split_ifs <;> omega
  have eq := sum_congr (s₁ := active s k) rfl (fun w _ => per w)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib] at eq
  simpa only [sum_const,smul_eq_mul,mul_one,active_size,sum_boole,Nat.cast_id,
    branches,excess,unused] using eq

theorem balance (c : Decision n k) (s : Finset (Address n)) :
    k + 1 + unused c s = sᶜ.card + (branches c s).card + excess c s + loss c s := by
  have := capacity c s
  have := demand c s
  omega

theorem no_idle (h : Covered c s) : unused c s = 0 := by
  apply card_eq_zero.mpr
  ext w
  simp only [not_mem_empty,iff_false]
  intro hw
  obtain ⟨ha,he⟩ := mem_filter.mp hw
  have := h w ha
  omega

theorem covered_balance (h : Covered c s) :
    k + 1 = sᶜ.card + (branches c s).card + excess c s + loss c s := by
  simpa only [no_idle h,add_zero] using balance c s

/-- Keep the degrees of branches outside an arbitrary chosen subset. -/
theorem weighted (h : Covered c s) (v : Finset (Site n k)) (hv : v ⊆ branches c s) :
    2 * sᶜ.card + 2*v.card + (∑ w ∈ branches c s \ v, degree c w) +
      excess c s + 2*loss c s ≤ 2*(k+1) := by
  let u := branches c s \ v
  have su : u ⊆ active s k := sdiff_subset.trans (filter_subset _ _)
  have ub : (∑ w ∈ u, degree c w) ≤ 2*u.card + excess c s := by
    calc
      _ ≤ ∑ w ∈ u, (2 + (degree c w - 2)) := by
        apply sum_le_sum
        intro w _
        omega
      _ = 2*u.card + ∑ w ∈ u, (degree c w - 2) := by
        rw [sum_add_distrib]; simp [Nat.mul_comm]
      _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset su) _
  have hu : u.card + v.card = (branches c s).card := card_sdiff_add_card_eq_card hv
  have := covered_balance h
  unfold u at *
  omega

theorem no_loss (h : loss c s = 0) :
    c.2.1 ∈ active s k ∧ ∀ j : Fin k, hits c s j = 2 := by
  unfold loss at h
  constructor
  · by_contra e
    rw [if_neg e] at h
    omega
  · intro j
    have one := single_le_sum (f := fun j => 2 - hits c s j)
      (fun i _ => Nat.zero_le _) (mem_univ j)
    dsimp only at one
    have := hits_le c s j
    omega

theorem no_excess (h : excess c s = 0) : ∀ w ∈ active s k, degree c w ≤ 2 := by
  intro w hw
  have one := single_le_sum (f := fun w => degree c w - 2)
    (fun i _ => Nat.zero_le _) hw
  dsimp only at one
  unfold excess at h
  omega
end
end PinLedger
#print axioms PinLedger.balance
#print axioms PinLedger.weighted
