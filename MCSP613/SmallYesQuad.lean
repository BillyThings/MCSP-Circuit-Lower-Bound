import MCSP613.SmallYesPatterns

namespace MCSP613.SmallYes
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ}

theorem free_bit (hn : 3 ≤ n) (x y : Address n) (h : hd x y ≤ 3)
    (i : Fin n) (hi : i ∉ diff x y) :
    Yes n (marked {x,y,flip i x,flip i y}) := by
  let D := diff x y
  change i ∉ D at hi
  obtain ⟨k,hk,hb⟩ := uniform_built hn x D h
  apply finish hb x (insert i D) (by rw [card_insert_of_not_mem hi]; omega)
  intro z
  rw [diff_subset]
  simp only [marked,decide_eq_true_eq,mem_insert,mem_singleton]
  have hf : diff x (flip i y) = insert i D := diff_flip_insert hi
  have hg : diff x (flip i x) = {i} := by
    rw [diff_flip_insert (by simp),diff_self]; rfl
  let E := diff x z
  have eq (w : Address n) : z = w ↔ E = diff x w := (diff_inj x).eq_iff.symm
  rw [eq x,eq y,eq (flip i x),eq (flip i y),hf,hg,diff_self]
  have hu : uniform x D z ↔ D ⊆ E ∨ Disjoint D E := by
    simp [uniform,subset_iff,disjoint_left,E]
  rw [hu]
  change (_ ∧ E ⊆ insert i D) ↔ E = ∅ ∨ E = D ∨ E = {i} ∨ E = insert i D
  constructor
  · rintro ⟨ha|ha,hs⟩
    · by_cases ht : i ∈ E
      · exact Or.inr (Or.inr (Or.inr (Subset.antisymm hs (insert_subset ht ha))))
      · refine Or.inr (Or.inl (Subset.antisymm ?_ ha))
        intro j hj
        exact (mem_insert.mp (hs hj)).resolve_left (fun e => ht (e ▸ hj))
    · have sub : E ⊆ {i} := by
        intro j hj
        exact mem_singleton.mpr ((mem_insert.mp (hs hj)).resolve_right
          (fun h => disjoint_left.mp ha h hj))
      by_cases ht : i ∈ E
      · exact Or.inr (Or.inr (Or.inl (Subset.antisymm sub (singleton_subset_iff.mpr ht))))
      · exact Or.inl (not_nonempty_iff_eq_empty.mp (fun ⟨j,hj⟩ =>
          ht (mem_singleton.mp (sub hj) ▸ hj)))
  · intro hr
    rcases hr with hr|hr|hr|hr <;> rw [hr] <;> simp [hi]

private theorem pairs_even {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (A : Finset (Fin n)) :
    (((i ∉ A ↔ j ∉ A) ↔ k ∉ A) ∧ A ⊆ {i,j,k}) ↔
      A = ∅ ∨ A = {i,j} ∨ A = {k,i} ∨ A = {k,j} := by
  constructor
  · rintro ⟨hp,hs⟩
    have he : A = (if i ∈ A then {i} else ∅) ∪ (if j ∈ A then {j} else ∅) ∪
        (if k ∈ A then {k} else ∅) := by
      ext l
      by_cases hi : l = i
      · subst l; simp [hij,hik]; split_ifs <;> simp_all
      by_cases hj : l = j
      · subst l; simp [hi,hjk]; split_ifs <;> simp_all
      by_cases hk : l = k
      · subst l; simp [hi,hj]; split_ifs <;> simp_all
      have hl : l ∉ A := fun h => by simpa [hi,hj,hk] using hs h
      split_ifs <;> simp [hl,hi,hj,hk]
    have sing (a b : Fin n) : ({a} : Finset _) ∪ {b} = {a,b} := by ext; simp
    split_ifs at he <;> simp_all [sing,pair_comm]
  · rintro (rfl|rfl|rfl|rfl) <;> simp [hij,hik,hjk,hij.symm,hik.symm,hjk.symm,insert_subset_iff]

theorem parity_quad (hn : 3 ≤ n) (x y u v : Address n) (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hy : diff x y = {i,j}) (hu : diff x u = {k,i}) (hv : diff x v = {k,j}) :
    Yes n (marked {x,y,u,v}) := by
  let f : Op := fun a b => decide ((x i = a) ↔ (x j = b))
  let g : Op := fun _ b => decide (x k = b)
  let op : Op := fun a b => decide (a = b)
  have h := ternary hn i j k f g op
  apply finish h x {i,j,k} (by simp [hij,hik,hjk])
  intro z
  rw [diff_subset]
  have eq (w : Address n) : z = w ↔ diff x z = diff x w := (diff_inj x).eq_iff.symm
  simp only [marked,decide_eq_true_eq,mem_insert,mem_singleton,eq x,eq y,eq u,eq v,
    diff_self,hy,hu,hv]
  have db (p q : Prop) [Decidable p] [Decidable q] : decide p = decide q ↔ (p ↔ q) :=
    by rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  simp only [f,g,op,decide_eq_true_eq,db]
  simpa using pairs_even hij hik hjk (diff x z)

end
end MCSP613.SmallYes
