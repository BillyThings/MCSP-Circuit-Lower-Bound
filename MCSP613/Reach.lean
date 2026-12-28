import MCSP613.Trace

/-! A requested internal gate pays for its own visit. It can create
at most one additional request, and none when one pin suffices. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

theorem parent_bound (c : Decision n g) (s : Finset (Fin g)) :
    (s.biUnion (parents c)).card ≤ 2*s.card := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i ∈ s, 2 := sum_le_sum (fun i _ => parent_card c i)
    _ = 2*s.card := by simp [mul_comm]

private theorem union_requests (d : Cut c) (K : Corners c) (x : Table n) :
    (visited d K x).card + (reached d K x).card ≤
      (seeds d).card + ((visited d K x).biUnion (needs K x)).card := by
  let V := visited d K x
  let R := reached d K x
  let A := V.image (node (n := n))
  let B := R.image (portWire c)
  have ha : A.card = V.card := card_image_of_injective V
    (by intro i j e; simpa [node] using e)
  have hb : B.card = R.card := card_image_of_injective R (port_injective c)
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro w hw hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨j,_,hj⟩ := mem_image.mp hz
    rcases j with j|a
    · have he : j.val = i := by simpa [node,portWire] using hj
      exact (mem_filter.mp hi).2.1 (he ▸ j.property)
    · simp [portWire,node] at hj
  have sub : A ∪ B ⊆ seeds d ∪ V.biUnion (needs K x) := by
    intro w hw
    have hq : Ask d K x w := by
      rcases mem_union.mp hw with h|h
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hi).2.2
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hj).2
    cases hq with
    | root h => exact mem_union_left _ h
    | step i hi hq hw => exact mem_union_right _ (mem_biUnion.mpr
        ⟨i,mem_filter.mpr ⟨mem_univ _,hi,hq⟩,hw⟩)
  have res := (card_le_card sub).trans (card_union_le _ _)
  rwa [card_union_of_disjoint dis,ha,hb] at res

theorem reach_bound (d : Cut c) (K : Corners c) (x : Table n) :
    (reached d K x).card + (failed K x).card ≤ 1 + 2*d.q + F c + L c := by
  let V := visited d K x
  let extra := (univ \ rawXor c) \ failed K x
  have hsub : failed K x ⊆ univ \ rawXor c := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun h =>
      (mem_sdiff.mp (mem_filter.mp hi).1).2 (mem_filter.mp h).1⟩
  have hc : extra.card + (failed K x).card = F c + L c := by
    have h1 := card_sdiff_add_card_eq_card hsub
    have h2 := card_sdiff_add_card_eq_card (subset_univ (rawXor c))
    rw [card_univ,Fintype.card_fin] at h2
    have h3 := gate_count c
    unfold M at h3
    unfold extra
    omega
  have hle : (V.biUnion (needs K x)).card ≤ V.card + extra.card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ i ∈ V, (1 + if i ∈ extra then 1 else 0) := by
        apply sum_le_sum
        intro i hi
        by_cases h : i ∈ failed K x
        · simp [needs,h]
        have he : i ∈ extra := mem_sdiff.mpr
          ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩,h⟩
        simpa [needs,h,he] using parent_card c i
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,sum_boole]
        simp only [smul_eq_mul,mul_one,Nat.cast_id]
        exact Nat.add_le_add_left (card_le_card (fun i hi => (mem_filter.mp hi).2)) _
  have hu := union_requests d K x
  have hs := seed_bound d
  unfold V at hle
  omega

end
end MCSP613
