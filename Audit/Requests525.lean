import Clash524
import Reach525
import Trace525

namespace Requests525
noncomputable section
open MCSP613 Finset
open scoped Classical

variable {n g : ℕ} {c : Decision n g}

/-- Use the actual corner requests so the conflict count is bounded. -/
theorem requests (hc : Optimal n c) (d : Cut c) (hside : d.side = sides c) :
    ∃ R : Requests d, R.C + 3 * size n ≤ 3 * (L c + 1 + desc n) := by
  obtain ⟨K⟩ := corner_exists hc
  refine ⟨{
    reached := fun s => reached d K (probe s)
    bad := fun s => failed K (probe s)
    good_value := fun i => (c.1 i).2.2 (K.left i) (K.right i)
    good := ?_
    bounded := fun s => Reach525.reach_bound d K (probe s)
    force := Trace525.trace_forces hc.1 d hside K
    omitted := omitted d K
    U := (unused d K).card
    C := (clash K).card
    omitted_le := ?_
    predict := predict K
    wrong := fun s => wrong d K (probe s)
    unanimous := ?_
    missing := fun s => Reach525.missing_bound d K (probe s)
    pins := fun s => Reach525.pin_bound d K (probe s)
  },Clash524.clash_bound hc K⟩
  · intro s i hi hf
    have hm : ¬misses K (probe s) i := fun h => hf (mem_filter.mpr ⟨hi,h⟩)
    unfold misses onInput at hm
    push_neg at hm
    rw [signal,gate_eval hc.1.1,hm.1,hm.2]
  · exact (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (MCSP613.blocked_le d) _)) _)
  · intro s i hi hw
    exact Classical.byContradiction fun h => hw (mem_filter.mpr ⟨hi,h⟩)

end
end Requests525
#check Requests525.requests
#print axioms Requests525.requests
