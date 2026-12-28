import MCSP613.SmallYesNo134Check

/-! From the finite check to a collision for arbitrary gate functions. -/
namespace MCSP613.NoProof.Check134
open C

def positive (t : W) : Prop := t = X ∨ t = Y ∨ t = Z

def Hit (F : W → W) := ∃ t, positive t ∧ ∃ u, ¬positive u ∧ F t = F u

theorem allC_spec {p : C → Bool} (h : allC p = true) (i : C) : p i = true := by
  simp only [allC,Bool.and_eq_true] at h
  cases i <;> tauto

theorem allB_spec {p : Bool → Bool} (h : allB p = true) (i : Bool) : p i = true := by
  simp only [allB,Bool.and_eq_true] at h
  cases i <;> tauto

theorem allO_spec {p : Op → Bool} (h : allO p = true) (f : Op) : p f = true := by
  have eq : f = op ⟨f false false, f false true, f true false, f true true⟩ := by
    funext a b; cases a <;> cases b <;> rfl
  rw [eq]
  exact allB_spec (allB_spec (allB_spec (allB_spec h _) _) _) _

theorem get_set (t : W) (i j : C) (v : Bool) :
    get (set t i v) j = if j = i then v else get t j := by
  cases i <;> cases j <;> rfl

theorem same_spec {t u : W} (h : same t u = true) : t = u := by
  cases t; cases u
  simp [same] at h ⊢
  tauto

theorem hit_spec {F : W → W} (h : hit F = true) : Hit F := by
  obtain ⟨u,hu,he⟩ := List.any_eq_true.mp h
  have hn : ¬positive u := by
    simp only [neg,List.mem_cons,List.not_mem_nil] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h <;>
      simp [positive,X,Y,Z] at *
  simp only [Bool.or_eq_true] at he
  rcases he with (h|h)|h
  · exact ⟨X,Or.inl rfl,u,hn,(same_spec h).symm⟩
  · exact ⟨Y,Or.inr (Or.inl rfl),u,hn,(same_spec h).symm⟩
  · exact ⟨Z,Or.inr (Or.inr rfl),u,hn,(same_spec h).symm⟩

theorem advance {F : W → W} (h : Hit F) (i j : C) (f : Op) :
    Hit (clear (next F i j f) j) := by
  obtain ⟨t,ht,u,hu,he⟩ := h
  exact ⟨t,ht,u,hu,by simp only [clear,next,he]⟩

theorem canonical (i j : C) (hij : i ≠ j) (f : Op) (l r : C) (hlr : l ≠ r) (h : Op)
    (p q : C) (hpr : p ≠ r) (hqr : q ≠ r) (hpq : p ≠ q) (k : Op) :
    let F := next (next id i j f) l r h
    ∃ t, positive t ∧ ∃ u, ¬positive u ∧
      (∀ v, v ≠ r → v ≠ p → v ≠ q → get (F t) v = get (F u) v) ∧
      k (get (F t) p) (get (F t) q) = k (get (F u) p) (get (F u) q) := by
  let G := next id i j f
  let L := clear (next G l r h) r
  have ok : two G = true := by
    have h0 := allC_spec (allC_spec checked i) j
    change (decide (i = j) || allO _) = true at h0
    simp only [hij,decide_false,Bool.false_or] at h0
    exact allO_spec h0 f
  have hh : Hit (clear (next L p q k) q) := by
    unfold two at ok
    rcases Bool.or_eq_true_iff.mp ok with ht|ht
    · exact advance (advance (hit_spec ht) l r h) p q k
    have he := allC_spec (allC_spec ht l) r
    simp only [hlr,decide_false,Bool.false_or] at he
    have he' : three L r = true := allO_spec he h
    unfold three at he'
    rcases Bool.or_eq_true_iff.mp he' with ht|ht
    · exact advance (hit_spec ht) p q k
    have hp := allC_spec ht p
    simp only [hpr,decide_false,Bool.false_or] at hp
    have hq := allC_spec hp q
    simp only [hqr,hpq.symm,or_self,decide_false,Bool.false_or] at hq
    exact hit_spec (allO_spec hq k)
  obtain ⟨t,ht,u,hu,he⟩ := hh
  refine ⟨t,ht,u,hu,?_,?_⟩
  · intro v hvr hvp hvq
    have e := congrArg (fun z => get z v) he
    simpa only [clear,next,get_set,if_neg hvq,if_neg hvp,L,G,if_neg hvr] using e
  · have e := congrArg (fun z => get z p) he
    simpa only [clear,next,get_set,if_neg hpq,if_pos,L,G,if_neg hpr,if_neg hqr] using e

end MCSP613.NoProof.Check134
