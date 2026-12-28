import Sparse524
import Layout523
import MCSP613.Predict

/-! Every wire used at two distinct non-parity gates gives a candidate
saving in the source cover. Removing the two gates touches at most
three candidate wires, counting the chosen source itself. -/
namespace Clash524
noncomputable section
open MCSP613 Sparse524 Finset
open scoped Classical

variable {n g : ℕ} {c : Decision n g} {s : Wires n g}

theorem gain (hc : Decides n c) {h : Finset (Fin g)} (hh : h ⊆ corners c)
    (hit : ∀ i ∈ h, ∃ w ∈ s, w ∈ parents c i) :
    size n + h.card ≤ L c + 1 + desc n + s.card := by
  let rem := (corners c \ h).image (fun i => (c.1 i).1)
  let keys := insert c.2.1 (s ∪ rem)
  have cov : Covers c keys := by
    intro i hi
    have hn : i ∈ corners c := by
      simp only [corners,mem_sdiff,mem_univ,allXor,mem_filter,true_and]
      exact fun hp => hi (parity _ hp)
    by_cases hm : i ∈ h
    · obtain ⟨w,hw,he⟩ := hit i hm
      have hin : w ∈ keys := mem_insert_of_mem (mem_union_left _ hw)
      simp only [parents,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · exact Or.inl hin
      · exact Or.inr hin
    exact Or.inl (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _
      (mem_sdiff.mpr ⟨hn,hm⟩))))
  have cap := sparse_cover hc cov (mem_insert_self _ _)
  have count : rem.card ≤ (corners c \ h).card := card_image_le
  have first : keys.card ≤ (s ∪ rem).card + 1 := card_insert_le _ _
  have second := card_union_le s rem
  have f := card_sdiff_add_card_eq_card hh
  unfold L
  omega

def Forks (c : Decision n g) (u : Wires n g) :=
  ∀ w ∈ u, ∃ i ∈ corners c, ∃ j ∈ corners c, i ≠ j ∧ w ∈ parents c i ∧ w ∈ parents c j

theorem select (c : Decision n g) (u : Wires n g) (hu : Forks c u) :
    ∃ s ⊆ u, ∃ h ⊆ corners c, (∀ i ∈ h, ∃ w ∈ s, w ∈ parents c i) ∧
      u.card + 3*s.card ≤ 3*h.card := by
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    by_cases he : u = ∅
    · exact ⟨∅,empty_subset _,∅,empty_subset _,by simp,by simp [he]⟩
    obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨i,hi,j,hj,ne,wi,wj⟩ := hu w hw
    let b := parents c i ∪ parents c j
    have wb : w ∈ b := mem_union_left _ wi
    have cap : b.card ≤ 3 := by
      have both := card_pos.mpr (show (parents c i ∩ parents c j).Nonempty from
        ⟨w,mem_inter.mpr ⟨wi,wj⟩⟩)
      have sum := card_union_add_card_inter (parents c i) (parents c j)
      unfold b
      have := parent_card c i
      have := parent_card c j
      omega
    have less : u \ b ⊂ u := ⟨sdiff_subset,fun bad => (mem_sdiff.mp (bad hw)).2 wb⟩
    obtain ⟨s,hs,h,hh,hit,sz⟩ := ih _ less (fun x hx => hu x (mem_sdiff.mp hx).1)
    have fresh (k) (hk : parents c k ⊆ b) : k ∉ h := by
      intro inH
      obtain ⟨v,hv,pin⟩ := hit k inH
      exact (mem_sdiff.mp (hs hv)).2 (hk pin)
    refine ⟨insert w s,insert_subset hw (hs.trans sdiff_subset),insert i (insert j h),
      insert_subset hi (insert_subset hj hh),?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact ⟨w,mem_insert_self _ _,wi⟩
      rcases mem_insert.mp hk with rfl|hk
      · exact ⟨w,mem_insert_self _ _,wj⟩
      obtain ⟨v,hv,pin⟩ := hit k hk
      exact ⟨v,mem_insert_of_mem hv,pin⟩
    · have fi : i ∉ h := fresh i subset_union_left
      have fj : j ∉ h := fresh j subset_union_right
      rw [card_insert_of_not_mem (show i ∉ insert j h by simp [fi,ne]),card_insert_of_not_mem fj]
      have loss := card_le_card (show u ⊆ (u \ b) ∪ b from by
        intro v hv
        by_cases vb : v ∈ b
        · exact mem_union_right _ vb
        exact mem_union_left _ (mem_sdiff.mpr ⟨hv,vb⟩))
      have := card_union_le (u \ b) b
      have := card_insert_le w s
      omega

theorem fork_bound (hc : Decides n c) {u : Wires n g} (hu : Forks c u) :
    u.card + 3 * size n ≤ 3 * (L c + 1 + desc n) := by
  obtain ⟨s,_,h,hh,hit,cap⟩ := select c u hu
  have := gain hc hh hit
  omega

theorem clash_bound (hc : Optimal n c) (K : Corners c) :
    (clash K).card + 3 * size n ≤ 3 * (L c + 1 + desc n) := by
  rw [← card_image_of_injective (clash K) (port_injective c)]
  apply fork_bound hc.1
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨⟨i,hi,h₁⟩,⟨j,hj,h₂⟩⟩ := (mem_filter.mp hv).2
  refine ⟨i,hi,j,hj,?_,?_,?_⟩
  · rintro rfl
    have diff := (Layout523.both (Layout523.minimal hc) i).2.2
    rcases h₁ with ⟨e,h⟩|⟨e,h⟩ <;> rcases h₂ with ⟨f,k⟩|⟨f,k⟩
    · exact Bool.false_ne_true (k.symm.trans h)
    · exact diff (e.trans f.symm)
    · exact diff (f.trans e.symm)
    · exact Bool.false_ne_true (k.symm.trans h)
  · simp only [parents,mem_insert,mem_singleton]
    exact h₁.imp (fun h => h.1.symm) (fun h => h.1.symm)
  · simp only [parents,mem_insert,mem_singleton]
    exact h₂.imp (fun h => h.1.symm) (fun h => h.1.symm)

/-- Use the actual corner requests so the conflict count is bounded. -/
theorem requests (hc : Optimal n c) (d : Cut c) (hside : d.side = sides c) :
    ∃ R : Requests d, R.C + 3 * size n ≤ 3 * (L c + 1 + desc n) := by
  obtain ⟨K⟩ := corner_exists hc
  refine ⟨{
    reached := fun s => reached d K (probe s)
    bad := fun s => failed K (probe s)
    good_value := fun i => (c.1 i).2.2 (K.left i) (K.right i)
    good := ?_
    bounded := fun s => reach_bound d K (probe s)
    force := trace_forces hc.1 d hside K
    omitted := omitted d K
    U := (unused d K).card
    C := (clash K).card
    omitted_le := ?_
    predict := predict K
    wrong := fun s => wrong d K (probe s)
    unanimous := ?_
    missing := fun s => missing_bound d K (probe s)
    pins := fun s => pin_bound d K (probe s)
  },clash_bound hc K⟩
  · intro s i hi hf
    have hm : ¬misses K (probe s) i := fun h => hf (mem_filter.mpr ⟨hi,h⟩)
    unfold misses onInput at hm
    push_neg at hm
    rw [signal,gate_eval hc.1.1,hm.1,hm.2]
  · exact (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (blocked_le d) _)) _)
  · intro s i hi hw
    exact Classical.byContradiction fun h => hw (mem_filter.mpr ⟨hi,h⟩)

end
end Clash524
#check Clash524.fork_bound
#check Clash524.clash_bound
#check Clash524.requests
#print axioms Clash524.requests
