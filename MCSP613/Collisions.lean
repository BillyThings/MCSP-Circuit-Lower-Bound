import MCSP613.Load

/-! A direct proof of the seven-way greedy step. In a private triple the
first gate has at most five owners. The middle gate adds none, the
last adds at most two. In an ordinary triple each extra pin adds at
most two owners besides the selected position. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

private theorem earlier (hc : Ordered c) {i j : Fin g} (h : node i ∈ parents c j) :
    i.val < j.val := by
  have e : available j.val (node (n := n) i) := by
    simp only [parents,mem_insert,mem_singleton] at h
    exact h.elim (fun eq => eq.symm ▸ (hc j).1) (fun eq => eq.symm ▸ (hc j).2)
  exact e

private theorem hit (D : Candidates c) (u : Finset (Address n)) (x : Address n)
    (hx : x ∈ u) (hu : u ⊆ D.pool) (a b : Fin g)
    (he : D.triple x = {D.first x,a,b}) (s : Finset (Address n))
    (h1 : load D u (D.first x) ⊆ s) (h2 : load D u a ⊆ s) (h3 : load D u b ⊆ s) :
    (u.filter (fun y => y = x ∨ ¬ Disjoint (D.triple x) (D.triple y))).card ≤ s.card := by
  apply card_le_card
  intro y hy
  obtain ⟨hy,hd⟩ := mem_filter.mp hy
  rcases hd with rfl|hd
  · exact h1 (mem_filter.mpr ⟨hx,first_mem D _ (hu hx)⟩)
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hd
  simp only [he,mem_insert,mem_singleton] at hi
  have hm : y ∈ load D u i := mem_filter.mpr ⟨hy,hj⟩
  rcases hi with rfl|rfl|rfl
  · exact h1 hm
  · exact h2 hm
  · exact h3 hm

private theorem private_middle (D : Candidates c) {u : Finset (Address n)}
    (hu : u ⊆ D.pool) (x) (hx : x ∈ u) (h : Fin g)
    (hp : privateLoad D u (D.first x) = ∅) (ht : h ∈ D.triple x)
    (hw : node h ∈ parents c (D.first x)) :
    load D u (D.first x) ⊆ load D u h := by
  have hraw := D.touch x (hu hx)
  have two : ∀ w ∈ parents c (D.first x), w = Sum.inl x ∨ w = node h := by
    simp only [parents,mem_insert,mem_singleton] at hw hraw ⊢
    rcases hw with h1|h1 <;> rw [← h1] at hraw ⊢ <;> simp [node] at hraw
    · intro w h2; rw [← hraw] at h2; exact h2.symm
    · intro w h2; rw [← hraw] at h2; exact h2
  intro y hy
  rcases through_pin D hu _ y hy with ho|⟨w,hw,he⟩
  · simp [hp] at ho
  rcases two w hw with rfl|rfl
  · have eq := mem_singleton.mp (raw_owners D u x he)
    exact eq.symm ▸ mem_filter.mpr ⟨hx,ht⟩
  · exact node_owners D hu h he

theorem collision_bound (hc : Ordered c) (D : Candidates c) : Peelable D.pool D.triple := by
  intro u hu hne
  let v := u.filter fun x => privateCase c (D.first x) (D.triple x)
  by_cases hp : v.Nonempty
  · obtain ⟨x,hx,hmax⟩ := exists_max_image v (fun y => (D.first y).val) hp
    obtain ⟨hxu,h,w,he,hh,hw⟩ := mem_filter.mp hx
    have no (i : Fin g) (hi : (D.first x).val ≤ i.val) : privateLoad D u i = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨y,hy⟩
      obtain ⟨hyu,z,hz,hi',hw'⟩ := mem_filter.mp hy
      have hlt := earlier hc hi'.1
      have hle := hmax y (mem_filter.mpr ⟨hyu,i,z,hz,hi',hw'⟩)
      omega
    have sub := private_middle D hu x hxu h (no _ le_rfl) (by simp [he]) hh.1
    obtain ⟨t,ht,ht'⟩ := other_pin D hu w (no w (earlier hc hw).le)
      _ hw (load D u h) ((node_owners D hu _).trans sub)
    refine ⟨x,hxu,?_⟩
    apply le_trans (hit D u x hxu hu h w he (load D u h ∪ t)
      (sub.trans subset_union_left) subset_union_left ht')
    exact (card_union_le _ _).trans (Nat.add_le_add (total_load D hu h) ht)
  · have no (i) : privateLoad D u i = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨y,hy⟩
      obtain ⟨hyu,z,hz,hi,hw⟩ := mem_filter.mp hy
      exact hp ⟨y,mem_filter.mpr ⟨hyu,i,z,hz,hi,hw⟩⟩
    obtain ⟨x,hx⟩ := hne
    obtain ⟨a,b,he,ha,hb⟩ := (D.form x (hu hx)).resolve_right
      (fun h => hp ⟨x,mem_filter.mpr ⟨hx,h⟩⟩)
    let s := load D u (D.first x)
    have hs : s.card ≤ 3 := by
      obtain ⟨t,ht,sub⟩ := other_pin D hu _ (no _) _ (D.touch x (hu hx)) _ (raw_owners D u x)
      exact (card_le_card sub).trans ((card_union_le _ _).trans (by simp; omega))
    have extra (i) (h : Sum.inl x ∈ parents c i ∨ node (D.first x) ∈ parents c i) :
        ∃ t : Finset (Address n), t.card ≤ 2 ∧ load D u i ⊆ s ∪ t := by
      rcases h with h|h
      · exact other_pin D hu i (no i) _ h s ((raw_owners D u x).trans
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hx,first_mem D _ (hu hx)⟩)))
      · exact other_pin D hu i (no i) _ h s (node_owners D hu _)
    obtain ⟨t,ht,st⟩ := extra a ha
    obtain ⟨r,hr,sr⟩ := extra b hb
    refine ⟨x,hx,?_⟩
    apply le_trans (hit D u x hx hu a b he (s ∪ t ∪ r)
      (subset_union_left.trans subset_union_left)
      (st.trans subset_union_left) (sr.trans (union_subset
        (subset_union_left.trans subset_union_left) subset_union_right)))
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add hs ht)) hr)

end
end MCSP613
