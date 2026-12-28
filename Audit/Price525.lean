import Group525
import ByGate523

/-! Give every omitted port full price. Apply the supplier estimate
to the other consumers of each physical gate and sum by supplier. -/
namespace Price525
noncomputable section
open MCSP613 Finset Flip523 Error525
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

def price (f : Sample n → Bool) (t : Option Bool) : ℝ :=
  match t with
  | none => 1/2
  | some b => 3/2 * rate f b

theorem full {f : Sample n → Bool} (v : variation f = 1/2) (t : Option Bool) :
    1/2 ≤ price f t := by
  cases t with
  | none => exact le_rfl
  | some b => rw [price,balanced b v]; norm_num

theorem shape (hc : Ordered c) (v : Layout c) (i) (hi : i ∈ rawXor c) :
    ∃ b, signal c i = fun w => xor (xor (probe w (v.raw i)) (supply c (v.other i) w)) b := by
  obtain ⟨b,hb⟩ := (mem_filter.mp ((mem_filter.mp hi).1 : i ∈ allXor c)).2
  refine ⟨b,?_⟩
  funext w
  unfold signal
  rw [gate_eval hc, hb]
  rcases v.pins i hi with e | e
  · have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    dsimp only at e1 e2
    rw [e1,e2]
    cases hh : v.other i <;> rfl
  · have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    dsimp only at e1 e2
    rw [e2,e1,Bool.xor_comm (read (probe w) _ _) (read (probe w) _ _)]
    cases hh : v.other i <;> rfl

theorem one (hc : Ordered c) (v : Layout c) (t : Fin g → Option Bool)
    (k : Address n ⊕ Fin g) :
    (∑ i ∈ ByGate523.group v k, (1/2 - price (signal c i) (t i))) ≤
      Sum.elim (fun _ => (0:ℝ)) (fun j => half (signal c j)) k := by
  cases k with
  | inl y =>
    refine sum_nonpos ?_
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have ne : v.raw i ≠ y := fun e => v.distinct i hi (by rw [he,e])
    apply sub_nonpos.mpr
    apply full
    rw [raw_formula hc v i hi,he]
    exact Walsh523.pair_variation _ _ ne
  | inr j =>
    let G := ByGate523.group v (.inr j)
    let S := G.filter (fun i => t i ≠ none)
    have inj : Set.InjOn v.raw ↑S := by
      intro a ha b hb eq
      obtain ⟨ha,ea⟩ := mem_filter.mp (mem_filter.mp ha).1
      obtain ⟨hb,eb⟩ := mem_filter.mp (mem_filter.mp hb).1
      exact v.unique _ ha _ hb (ea.trans eb.symm) eq
    have sh (i) (hi : i ∈ S) :
        ∃ b, signal c i = fun w => xor (xor (probe w (v.raw i)) (signal c j w)) b := by
      obtain ⟨hi,he⟩ := mem_filter.mp (mem_filter.mp hi).1
      have h := shape hc v i hi
      rw [he] at h
      exact h
    have sub : S ⊆ G := filter_subset _ _
    have eq : (∑ i ∈ S, (1/2 - price (signal c i) (t i))) =
        ∑ i ∈ G, (1/2 - price (signal c i) (t i)) := by
      apply sum_subset sub
      intro i hi hs
      have e : t i = none := Classical.byContradiction fun h => hs (mem_filter.mpr ⟨hi,h⟩)
      rw [e,price,sub_self]
    rw [← eq]
    refine le_trans (le_of_eq (sum_congr rfl ?_))
      (Group525.group S v.raw (signal c j) (signal c) (fun i => (t i).getD false) inj sh)
    intro i hi
    have ht := (mem_filter.mp hi).2
    cases h : t i with
    | none => exact False.elim (ht h)
    | some b => simp [h,price]

theorem all (hc : Ordered c) (v : Layout c) (t : Fin g → Option Bool) :
    (M c:ℝ)/2 ≤ (∑ i ∈ rawXor c, price (signal c i) (t i)) +
      ∑ j, half (signal c j) := by
  have h := sum_le_sum (s := (univ : Finset (Address n ⊕ Fin g))) (fun k _ => one hc v t k)
  simp only [ByGate523.group] at h
  rw [sum_fiberwise,Fintype.sum_sum_type,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  simp only [Sum.elim_inl,Sum.elim_inr,sum_const_zero,zero_add] at h
  unfold M
  linarith only [h]

theorem ports (hc : Ordered c) (v : Layout c) (t : Port c → Option Bool) :
    (M c:ℝ)/2 + (p c:ℝ)/2 ≤
      (∑ i : Port c, price (fun w => values c (probe w) i) (t i)) +
      (∑ i ∈ rawXor c, half (signal c i)) +
      (∑ i ∈ corners c, half (signal c i)) + (F c:ℝ)/2 := by
  let tag := fun i => if hi : i ∈ rawXor c then t (.inl ⟨i,hi⟩) else none
  have h := all hc v tag
  have part := sum_sdiff (subset_univ (allXor c)) (f := fun j => half (signal c j))
  have inner := sum_sdiff (show rawXor c ⊆ allXor c from filter_subset _ _)
    (f := fun j => half (signal c j))
  rw [← part,← inner] at h
  have bound := sum_le_card_nsmul (innerXor c) (fun i => half (signal c i)) (1/2)
    (fun i _ => half_le _)
  rw [nsmul_eq_mul] at bound
  have raw : (∑ i : ↥(rawXor c), price (signal c i.val) (t (.inl i))) =
      ∑ i ∈ rawXor c, price (signal c i) (tag i) := by
    rw [← Finset.sum_attach (rawXor c) (fun i => price (signal c i) (tag i))]
    apply sum_congr rfl
    intro i _
    simp only [tag,dif_pos i.property]
  have low : (∑ _i : ↥(direct c), (1/2:ℝ)) ≤
      ∑ i : ↥(direct c), price (fun s => probe s i.val) (t (.inr i)) :=
    sum_le_sum fun i _ => full (Walsh523.raw_variation _) _
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at low
  rw [Fintype.sum_sum_type]
  change _ ≤ ((∑ i : ↥(rawXor c), price (signal c i.val) (t (.inl i))) +
    ∑ i : ↥(direct c), price (fun s => probe s i.val) (t (.inr i))) + _ + _ + _
  rw [raw]
  unfold p F corners innerXor
  unfold innerXor at bound
  linarith only [h,low,bound]

end
end Price525
#print axioms Price525.ports
