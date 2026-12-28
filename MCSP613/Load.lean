import MCSP613.Triples

/-! Incidences through the same computed pin are charged to the same
triple as its supplying gate. This accounts for overlaps automatically. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

def load (D : Candidates c) (u : Finset (Address n)) (i : Fin g) :=
  u.filter fun x => i ∈ D.triple x

def privateLoad (D : Candidates c) (u : Finset (Address n)) (i : Fin g) :=
  u.filter fun x => ∃ w, D.triple x = {D.first x,i,w} ∧ exclusive c i (D.first x) ∧
    node (D.first x) ∈ parents c w

def owners (D : Candidates c) (u : Finset (Address n)) (v : Site n g) :=
  u.filter fun x => Sum.inl x = v ∨ node (D.first x) = v

theorem through_pin (D : Candidates c) {u : Finset (Address n)} (hu : u ⊆ D.pool)
    (i : Fin g) (x : Address n) (hx : x ∈ load D u i) :
    x ∈ privateLoad D u i ∨ ∃ v ∈ parents c i, x ∈ owners D u v := by
  obtain ⟨h,ht⟩ := mem_filter.mp hx
  have raw (j) (hj : Sum.inl x ∈ parents c j) :
      ∃ v ∈ parents c j, x ∈ owners D u v :=
    ⟨_,hj,mem_filter.mpr ⟨h,Or.inl rfl⟩⟩
  have proc (j) (hj : node (D.first x) ∈ parents c j) :
      ∃ v ∈ parents c j, x ∈ owners D u v :=
    ⟨_,hj,mem_filter.mpr ⟨h,Or.inr rfl⟩⟩
  rcases D.form x (hu h) with ⟨a,b,ht',ha,hb⟩|⟨a,b,ht',ha,hb⟩
  · simp only [ht',mem_insert,mem_singleton] at ht
    apply Or.inr
    rcases ht with rfl|rfl|rfl
    · exact raw _ (D.touch x (hu h))
    · exact ha.elim (raw _) (proc _)
    · exact hb.elim (raw _) (proc _)
  · simp only [ht',mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact Or.inr (raw _ (D.touch x (hu h)))
    · exact Or.inl (mem_filter.mpr ⟨h,b,ht',ha,hb⟩)
    · exact Or.inr (proc _ hb)

theorem owners_bound (D : Candidates c) {u : Finset (Address n)} (hu : u ⊆ D.pool)
    (v : Site n g) : (owners D u v).card ≤ 2 := by
  rcases v with a | (i|o)
  · have h : owners D u (.inl a) ⊆ {a} := by
      intro x hx
      have he := (mem_filter.mp hx).2
      simpa [node] using he
    exact (card_le_card h).trans (by simp)
  · apply le_trans _ (parent_card c i)
    apply card_le_card_of_injOn (fun x => Sum.inl x) _ Sum.inl_injective.injOn
    intro x hx
    obtain ⟨h,he⟩ := mem_filter.mp hx
    have eq : D.first x = i := by simpa [node] using he
    exact eq ▸ D.touch x (hu h)
  · have h : owners D u (.inr (.inr o)) = ∅ := by
      ext; simp [owners,node]
    simp [h]

private theorem unique_raw (i j : Fin g) (x y : Address n)
    (hj : node i ∈ parents c j) (hx : Sum.inl x ∈ parents c j)
    (hy : Sum.inl y ∈ parents c j) : x = y := by
  simp only [parents,mem_insert,mem_singleton,node] at hj hx hy
  rcases hj with h|h <;> rw [← h] at hx hy <;> simp at hx hy <;>
    exact Sum.inl.inj (hx.trans hy.symm)

theorem private_one (D : Candidates c) {u : Finset (Address n)} (hu : u ⊆ D.pool)
    (i : Fin g) : (privateLoad D u i).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨h,_,_,he,_⟩ := mem_filter.mp hx
  obtain ⟨h',_,_,he',_⟩ := mem_filter.mp hy
  have eq := he.2.2 _ he'.1
  exact unique_raw i (D.first x) x y he.1 (D.touch _ (hu h)) (eq ▸ D.touch _ (hu h'))

theorem total_load (D : Candidates c) {u : Finset (Address n)} (hu : u ⊆ D.pool)
    (i : Fin g) : (load D u i).card ≤ 5 := by
  have sub : load D u i ⊆ privateLoad D u i ∪ (parents c i).biUnion (owners D u) := by
    intro x hx
    exact mem_union.mpr ((through_pin D hu i x hx).imp_right mem_biUnion.mpr)
  have h : ((parents c i).biUnion (owners D u)).card ≤ 4 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _a ∈ parents c i, 2 := sum_le_sum (fun a _ => owners_bound D hu a)
      _ ≤ 4 := by simp; have := parent_card c i; omega
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (private_one D hu i) h))

theorem other_pin (D : Candidates c) {u : Finset (Address n)} (hu : u ⊆ D.pool)
    (i : Fin g) (hp : privateLoad D u i = ∅) (v : Site n g) (hv : v ∈ parents c i)
    (s : Finset (Address n)) (hs : owners D u v ⊆ s) :
    ∃ t : Finset (Address n), t.card ≤ 2 ∧ load D u i ⊆ s ∪ t := by
  have h : ∃ w, ∀ a ∈ parents c i, a = v ∨ a = w := by
    simp only [parents,mem_insert,mem_singleton] at hv ⊢
    rcases hv with rfl|rfl
    · exact ⟨_,fun _ h => h⟩
    · exact ⟨_,fun _ h => h.symm⟩
  obtain ⟨w,hw⟩ := h
  refine ⟨owners D u w,owners_bound D hu w,?_⟩
  intro x hx
  rcases through_pin D hu _ x hx with h|⟨a,ha,he⟩
  · simp [hp] at h
  rcases hw a ha with rfl|rfl
  · exact mem_union_left _ (hs he)
  · exact mem_union_right _ he

theorem node_owners (D : Candidates c) {u : Finset (Address n)} (hu : u ⊆ D.pool)
    (i : Fin g) : owners D u (node i) ⊆ load D u i := by
  intro x hx
  obtain ⟨h,he⟩ := mem_filter.mp hx
  have eq : D.first x = i := by simpa [node] using he
  exact mem_filter.mpr ⟨h,eq ▸ first_mem D x (hu h)⟩

theorem raw_owners (D : Candidates c) (u : Finset (Address n)) (x : Address n) :
    owners D u (.inl x) ⊆ {x} := by
  intro y hy
  simpa [node] using (mem_filter.mp hy).2

end
end MCSP613
