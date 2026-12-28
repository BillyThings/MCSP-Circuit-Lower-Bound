import MCSP613.Collisions

/-! Minimality rules out dead slots and a gate used only by another
gate that already sees one of its two inputs. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

theorem has_consumer (hc : Optimal n c) (i : Fin g) (hi : c.2.1 ≠ node i) :
    ∃ j, node i ∈ parents c j := by
  by_contra h
  have rem : ∀ z ∈ ({i} : Finset _), Removable c {i} (fun _ => True) z := by
    intro z hz
    rw [mem_singleton.mp hz]
    exact Or.inr (Or.inr ⟨hi,fun j hj => (h ⟨j,hj⟩).elim⟩)
  obtain ⟨r,hr,d,hd,he⟩ := compress hc.1.1 _ _ rem
  have ht := hc.2 d ⟨hd,fun t => by rw [he t trivial]; exact hc.1.2 t⟩
  rw [card_singleton] at hr
  omega

theorem gate_before (hc : Ordered c) {i j : Fin g} (h : node i ∈ parents c j) : i < j := by
  have e : available j.val (node (n := n) i) := by
    simp only [parents,mem_insert,mem_singleton] at h
    exact h.elim (fun eq => eq.symm ▸ (hc j).1) (fun eq => eq.symm ▸ (hc j).2)
  exact e

private theorem uses_both (hc : Ordered c) (i j : Fin g) (x : Address n)
    (ha : Sum.inl x ∈ parents c j) (hb : node i ∈ parents c j) :
    ∃ f : Op, ∀ t, run c t g j = f (t x) (run c t g i) := by
  simp only [parents,mem_insert,mem_singleton] at ha hb
  rcases ha with ha|ha <;> rw [← ha] at hb <;> simp [node] at hb
  · refine ⟨(c.1 j).2.2,fun t => ?_⟩
    rw [gate_eval hc,← ha,← hb]; rfl
  · refine ⟨fun a b => (c.1 j).2.2 b a,fun t => ?_⟩
    rw [gate_eval hc,← ha,← hb]; rfl

theorem no_fusion (hc : Optimal n c) (i j : Fin g) (x : Address n)
    (hi : Sum.inl x ∈ parents c i) (hj : Sum.inl x ∈ parents c j)
    (hx : exclusive c i j) : False := by
  have hlt := gate_before hc.1.1 hx.1
  obtain ⟨f,hf⟩ := uses_both hc.1.1 i j x hj hx.1
  have proj : ∃ q : Op, ∀ t, t x = q (onInput c t (c.1 i).1)
      (onInput c t (c.1 i).2.1) := by
    simp only [parents,mem_insert,mem_singleton] at hi
    rcases hi with h|h
    · exact ⟨fun a _ => a,fun t => by rw [← h]; rfl⟩
    · exact ⟨fun _ b => b,fun t => by rw [← h]; rfl⟩
  obtain ⟨q,hq⟩ := proj
  let fused : Gate (Address n) g := ((c.1 i).1,(c.1 i).2.1,
    fun a b => f (q a b) ((c.1 i).2.2 a b))
  let d : Decision n g := (fun k => if k = j then fused else c.1 k,c.2)
  have hd : Ordered d := by
    intro k
    dsimp only [d]
    split
    · subst k
      have trans (w : Site n g) (hw : available i.val w) : available j.val w := by
        rcases w with a | (l|a)
        · trivial
        · exact lt_trans (show l < i from hw) hlt
        · trivial
      exact ⟨trans _ (hc.1.1 i).1,trans _ (hc.1.1 i).2⟩
    · exact hc.1.1 k
  have eq : eval d = eval c := by
    funext t
    have runeq : run d t g = run c t g := by
      apply fixed_run hd
      intro k
      by_cases hk : k = j
      · subst k
        simp only [d,if_pos,fused]
        rw [hf t,hq t,gate_eval hc.1.1 t i]
        rfl
      · simp only [d,if_neg hk]
        exact gate_eval hc.1.1 t k
    unfold eval; rw [runeq]
  have opt : Optimal n d := ⟨⟨hd,by rw [eq]; exact hc.1.2⟩,hc.2⟩
  obtain ⟨k,hk⟩ := has_consumer opt i hx.2.1
  by_cases he : k = j
  · subst k
    have hv : node i ∈ parents c i := by simpa [parents,d,fused] using hk
    exact lt_irrefl _ (gate_before hc.1.1 hv)
  · have hv : node i ∈ parents c k := by simpa [parents,d,he] using hk
    exact he (hx.2.2 k hv)

theorem forced_pin (K : Corners c) (hc : Ordered c) (x : Address n) (j : Fin g)
    (hj : j ∈ corners c) (hx : Sum.inl x ∈ parents c j) :
    ∃ b, Frozen c (fun t => t x = b) j := by
  simp only [parents,mem_insert,mem_singleton] at hx
  rcases hx with h|h
  · refine ⟨!(K.left j),!((c.1 j).2.2 (K.left j) (K.right j)),fun t ht => ?_⟩
    rw [gate_eval hc,← h,K.rule j hj]; simp [read,ht]
  · refine ⟨!(K.right j),!((c.1 j).2.2 (K.left j) (K.right j)),fun t ht => ?_⟩
    rw [gate_eval hc,← h,K.rule j hj]; simp [read,ht]

theorem not_forced_output (hc : Decides n c) (hs : desc n + 1 < size n)
    (x : Address n) (b : Bool) (j : Fin g) (hf : Frozen c (fun t => t x = b) j) :
    c.2.1 ≠ node j := by
  intro hj
  obtain ⟨z,hz⟩ := hf
  have hyp (t : Table n) (ht : t x = b) : Yes n t := by
    have h := (hc.2 _).mpr (constant_yes n b)
    apply (hc.2 t).mp
    simp only [eval,hj,node,read,hz _ ht]
    simpa only [eval,hj,node,read,hz (fun _ => b) rfl] using h
  let f : Table n → {t : Table n // Yes n t} × Bool := fun t =>
    (⟨Function.update t x b,hyp _ (by simp)⟩,t x)
  have inj : Function.Injective f := by
    intro t u he
    have eq := congrArg (fun r => r.1.val) he
    have ex : t x = u x := congrArg Prod.snd he
    funext y
    by_cases h : y = x
    · rwa [h]
    · simpa [f,h] using congrFun eq y
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,address_card] at h
  have he := h.trans (Nat.mul_le_mul_right 2 (yes_card n))
  rw [← pow_succ] at he
  exact (not_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) hs)) he

end
end MCSP613
