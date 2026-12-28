import Reindex521
import MCSP613.Triples

/-! Local certificates combine on any common restriction. Disjointness
enters separately, only to evaluate the cardinality of the union. -/
namespace Joint521
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {T U : Finset (Fin g)}
  {P Q : Table n → Prop} {i : Fin g}

theorem mono (sub : T ⊆ U) (narrow : ∀ t, Q t → P t) (h : Removable c T P i) :
    Removable c U Q i := by
  have freeze (j) (a : Frozen c P j) : Frozen c Q j := by
    obtain ⟨v,hv⟩ := a
    exact ⟨v,fun t ht => hv t (narrow t ht)⟩
  rcases h with hf | ⟨w,hw,f,he⟩ | ⟨ho,hp⟩
  · exact Or.inl (freeze i hf)
  · exact Or.inr (Or.inl ⟨w,hw,f,fun t ht => he t (narrow t ht)⟩)
  · refine Or.inr (Or.inr ⟨ho,fun j hj => ?_⟩)
    exact ⟨sub (hp j hj).1,freeze j (hp j hj).2⟩

theorem glue {α : Type} (s : Finset α) (F : α → Finset (Fin g)) (p : α → Table n → Prop)
    (localOK : ∀ x ∈ s, ∀ i ∈ F x, Removable c (F x) (p x) i)
    (joint : ∀ x ∈ s, ∀ t, Q t → p x t) :
    ∀ i ∈ s.biUnion F, Removable c (s.biUnion F) Q i := by
  intro i hi
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hi
  exact mono (fun _ hi => mem_biUnion.mpr ⟨x,hx,hi⟩) (joint x hx) (localOK x hx i h)

/-- Freeze one argument of any binary truth table. -/
theorem partial_eval (hc : Ordered c) {w : Site n g} (hw : w ∈ parents c i)
    (v : Bool) (hv : ∀ t, P t → onInput c t w = v) : UnaryOn c P i := by
  simp only [parents,mem_insert,mem_singleton] at hw
  unfold onInput at hv
  rcases hw with rfl | rfl
  · refine ⟨(c.1 i).2.1,by simp [parents],(c.1 i).2.2 v,?_⟩
    intro t ht
    rw [gate_eval hc,hv t ht]
    rfl
  · refine ⟨(c.1 i).1,by simp [parents],fun z => (c.1 i).2.2 z v,?_⟩
    intro t ht
    rw [gate_eval hc,hv t ht]
    rfl

theorem certify (hc : Ordered c) (D : Candidates c) (x) (hx : x ∈ D.pool) :
    ∀ i ∈ D.triple x, Removable c (D.triple x) (fun t => t x = D.bit x) i := by
  have f := D.force x hx
  have child (j) (h : Sum.inl x ∈ parents c j ∨ node (D.first x) ∈ parents c j) :
      Removable c (D.triple x) (fun t => t x = D.bit x) j := by
    apply Or.inr
    apply Or.inl
    rcases h with h|h
    · exact partial_eval hc h (D.bit x) (fun _ ht => ht)
    · obtain ⟨v,hv⟩ := f
      exact partial_eval hc h v hv
  intro i hi
  rcases D.form x hx with ⟨a,b,h,ha,hb⟩|⟨a,b,h,ha,hb⟩
  · simp only [h,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact Or.inl f
    · exact child _ ha
    · exact child _ hb
  · simp only [h,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact Or.inl f
    · refine Or.inr (Or.inr ⟨ha.2.1,fun j hj => ?_⟩)
      rw [ha.2.2 j hj]
      exact ⟨by simp [h],f⟩
    · exact child _ (Or.inr hb)

def matchesPins (D : Candidates c) (s : Finset (Address n)) (t : Table n) :=
  ∀ x ∈ s, t x = D.bit x

theorem inhabitedPins (D : Candidates c) (s : Finset (Address n)) :
    ∃ t, matchesPins D s t := ⟨D.bit,fun _ _ => rfl⟩

theorem strong (hc : Ordered c) (D : Candidates c) (s : Finset (Address n)) (hs : s ⊆ D.pool) :
    ∃ d : Decision n (s.biUnion D.triple)ᶜ.card, Ordered d ∧ ∀ t, matchesPins D s t →
      eval d t = eval c t ∧ ∀ j, run d t (s.biUnion D.triple)ᶜ.card j =
        run c t g ((Reindex521.enum (s.biUnion D.triple)) j).val := by
  apply Reindex521.rebuild hc
  apply Resolve521.of_rev27 hc
  exact glue s D.triple (fun x t => t x = D.bit x)
    (fun x hx => certify hc D x (hs hx)) (fun x hx _ ht => ht x hx)

theorem union_correct (hc : Ordered c) (D : Candidates c) (s : Finset (Address n))
    (hs : s ⊆ D.pool) :
    ∃ r : ℕ, r + (s.biUnion D.triple).card = g ∧ ∃ d : Decision n r, Ordered d ∧
      ∀ t, matchesPins D s t → eval d t = eval c t := by
  obtain ⟨d,hd,h⟩ := strong hc D s hs
  exact ⟨_,by simp,d,hd,fun t ht => (h t ht).1⟩

theorem three_count (D : Candidates c) (s : Finset (Address n))
    (hs : s ⊆ D.pool) (hsep : Separate s D.triple) :
    (s.biUnion D.triple).card = 3 * s.card := by
  have h : (↑s : Set _).PairwiseDisjoint D.triple := fun i hi j hj ne => hsep i hi j hj ne
  rw [card_biUnion h]
  calc
    _ = ∑ _x ∈ s, 3 := sum_congr rfl (fun x hx => D.three x (hs hx))
    _ = _ := by simp [mul_comm]

theorem simultaneous (hc : Decides n c) (D : Candidates c) (s : Finset (Address n))
    (hs : s ⊆ D.pool) (hsep : Separate s D.triple)
    (b : Bool) (hb : ∀ x ∈ s, D.bit x = b) :
    ∃ r : ℕ, r + 3 * s.card = g ∧ ∃ d : Decision n r, Ordered d ∧
      ∀ t, pins s b t → (eval d t = true ↔ Yes n t) := by
  obtain ⟨r,h,d,hd,he⟩ := union_correct hc.1 D s hs
  rw [three_count D s hs hsep] at h
  refine ⟨r,h,d,hd,fun t ht => ?_⟩
  rw [he t (fun x hx => (ht x hx).trans (hb x hx).symm)]
  exact hc.2 t
end
end Joint521

#check Joint521.strong
#check Joint521.simultaneous
#print axioms Joint521.simultaneous
