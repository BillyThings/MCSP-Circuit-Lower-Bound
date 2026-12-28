import MCSP613.Paths

/-! Structural elimination for arbitrary predicates on the decision inputs.
A dropped gate either goes unread or is represented by a unary function
of any strictly earlier live wire. The reference need not be a parent. -/
namespace Resolve521
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {T B : Finset (Fin g)} {P : Table n → Prop}

def live (B : Finset (Fin g)) (w : Site n g) := ∀ i ∈ B, w ≠ node i

structure Plan (c : Decision n g) (T B : Finset (Fin g)) (P : Table n → Prop) : Prop where
  sub : B ⊆ T
  out : live B c.2.1
  kept : ∀ j ∉ T, ∀ w ∈ parents c j, live B w
  bypass : ∀ i ∈ T, i ∉ B → ∃ w : Site n g, live B w ∧ level w < level (node (n := n) i) ∧
    ∃ f : Bool → Bool, ∀ t, P t → run c t g i = f (onInput c t w)

/-- Values private to deleted constant consumers need never be reconstructed. -/
def discard (c : Decision n g) (T : Finset (Fin g)) (P : Table n → Prop) :=
  T.filter (PrivateTo c T P)

theorem of_rev27 (hc : Ordered c) (ht : ∀ i ∈ T, Removable c T P i) :
    Plan c T (discard c T P) P := by
  have usable (j : Fin g) (h : ¬(j ∈ T ∧ Frozen c P j)) (v) (hv : v ∈ parents c j) :
      live (discard c T P) v := by
    intro i hi e
    subst v
    exact h ((mem_filter.mp hi).2.2 j hv)
  refine ⟨filter_subset _ _,fun i hi => (mem_filter.mp hi).2.1,
    fun j hj => usable j (fun h => hj h.1),?_⟩
  intro i hi safe
  by_cases hf : Frozen c P i
  · obtain ⟨b,hb⟩ := hf
    refine ⟨.inr (.inr ()),fun j _ => ?_,?_,fun _ => b,hb⟩
    · simp [node]
    · simp [level,node]
  have hu : UnaryOn c P i := ((ht i hi).resolve_left hf).resolve_right
    (fun hp => safe (mem_filter.mpr ⟨hi,hp⟩))
  obtain ⟨v,hv,f,eq⟩ := hu
  exact ⟨v,usable i (fun h => hf h.2) v hv,parent_lower hc hv,f,eq⟩

theorem unary (f : Bool → Bool) :
    (∀ b, f b = f false) ∨ (∀ b, f b = xor b (f false)) := by
  by_cases h : f false = f true
  · left; intro b; cases b <;> simp [h]
  · right; intro b; cases b <;> simp [Bool.eq_not_of_ne (Ne.symm h)]

/-- Resolve in the original numbering. No deleted target remains. -/
theorem resolve (pl : Plan c T B P) (v : Site n g) (hv : live B v) :
    ∃ z : Site n g, live T z ∧ level z ≤ level v ∧
      ∃ b, ∀ t, P t → onInput c t v = xor (onInput c t z) b := by
  induction v using (measure (level (n := n) (g := g))).wf.induction with
  | h v ih =>
    by_cases done : live T v
    · exact ⟨v,done,le_rfl,false,fun _ _ => (Bool.xor_false _).symm⟩
    unfold live at done
    push_neg at done
    obtain ⟨i,hi,rfl⟩ := done
    obtain ⟨z,hz,lt,f,eq⟩ := pl.bypass i hi (fun h => hv i h rfl)
    rcases unary f with fixed|signed
    · refine ⟨.inr (.inr ()),fun j _ => by simp [node],Nat.zero_le _,f false,?_⟩
      intro t ht
      change run c t g i = xor false (f false)
      rw [eq t ht,fixed,Bool.false_xor]
    obtain ⟨u,ok,lower,b,hb⟩ := ih z lt hz
    refine ⟨u,ok,lower.trans lt.le,xor b (f false),?_⟩
    intro t ht
    change run c t g i = _
    rw [eq t ht,signed,hb t ht,Bool.xor_assoc]

end
end Resolve521
#check Resolve521.resolve
#print axioms Resolve521.of_rev27
