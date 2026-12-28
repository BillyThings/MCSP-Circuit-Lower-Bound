import MCSP613.SmallNoFront

/-! The unique possible fan-out is consumed at the first gate if no
pair of coordinates can be compressed directly. -/
namespace MCSP613.NoProof
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Gen n g} {A : Finset (Fin n)} {p : Address n}
  {S : Finset (Address n)}

theorem max_degree (h : least c A p S) (he : essential A p S) (ha : 2 ≤ A.card)
    (hg : g ≤ A.card) (u : Site n g) (hu : u ∈ sites A g) : degree c u ≤ 2 := by
  have lo (w) (hw : w ∈ sites A g) : 1 ≤ degree c w := by
    by_cases ho : w = c.2.1
    · simp [degree,ho]
    have huse : (consumers c w).Nonempty := by
      rcases mem_union.mp hw with h1|h2
      · obtain ⟨a,ha',rfl⟩ := mem_image.mp h1
        obtain ⟨j,hj⟩ := touches_raw h.1 (output_wire h.1 he ha) ha' (he a ha')
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h2
        obtain ⟨j,hj⟩ := useful h i (Ne.symm ho)
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    exact le_trans (card_pos.mpr huse) (Nat.le_add_right _ _)
  have step (w) (hw : w ∈ sites A g) :
      (1 + if w = u then degree c u - 1 else 0) ≤ degree c w := by
    have := lo w hw
    by_cases e : w = u
    · subst w; rw [if_pos rfl]; omega
    · rw [if_neg e]; omega
  have hh := (sum_le_sum step).trans (total_uses c (sites A g))
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_ite_eq',if_pos hu,sites_count] at hh
  omega

theorem two_uses {i j : Fin g} {w : Site n g} (hi : w ∈ parents c i)
    (hj : w ∈ parents c j) (ne : i ≠ j) : 2 ≤ degree c w := by
  have sub : ({i,j} : Finset _) ⊆ consumers c w := by
    intro a ha
    rcases mem_insert.mp ha with h|h
    · exact mem_filter.mpr ⟨mem_univ _,h.symm ▸ hi⟩
    · exact mem_filter.mpr ⟨mem_univ _,(mem_singleton.mp h).symm ▸ hj⟩
  have hd := card_le_card sub
  simp [ne] at hd
  exact le_trans hd (Nat.le_add_right _ _)

theorem belongs (h : least c A p S) {i : Fin g} {w : Site n g} (hw : w ∈ parents c i) :
    w ∈ sites A g := by
  rcases live_pin h hw with ⟨a,ha,rfl⟩|⟨j,rfl⟩
  · exact mem_union_left _ (mem_image_of_mem _ ha)
  · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))

theorem tail_of_branch (h : least c A p S) (he : essential A p S) (ha : 2 ≤ A.card)
    (hg : g ≤ A.card) {i : Fin g} (h0 : i.val = 0) {w : Site n g} (hw : w ∈ parents c i)
    (hd : 2 ≤ degree c w) :
    LinearTail c ∧ ∀ j, ∀ v ∈ parents c i, v ∈ parents c j → i ≠ j → v = w := by
  have single : ((sites A g).filter fun v => 2 ≤ degree c v).card ≤ 1 := by
    have := wire_count h he ha
    omega
  have eq {v} (hv : v ∈ sites A g) (hd' : 2 ≤ degree c v) : v = w :=
    card_le_one.mp single v (mem_filter.mpr ⟨hv,hd'⟩) w (mem_filter.mpr ⟨belongs h hw,hd⟩)
  refine ⟨?_,fun _ _ hh h' ne => eq (belongs h hh) (two_uses hh h' ne)⟩
  intro j k hj hk v hv hv'
  by_contra ne
  have e := eq (belongs h hv) (two_uses hv hv' ne)
  subst v
  have sub : ({i,j,k} : Finset _) ⊆ consumers c w := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases ha with rfl|rfl|rfl <;> assumption
  have hij : i ≠ j := by omega
  have hik : i ≠ k := by omega
  have hh := card_le_card sub
  have hmax := max_degree h he ha hg w (belongs h hw)
  simp [hij,hik,ne] at hh
  unfold degree at hmax
  omega

theorem first_raw (h : least c A p S) (i : Fin g) (hi : i.val = 0) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ (c.1 i).1 = Sum.inl a ∧ (c.1 i).2.1 = Sum.inl b := by
  have aux (v) (hv : v ∈ parents c i) : ∃ a ∈ A, v = Sum.inl a := by
    rcases live_pin h hv with ha|⟨j,rfl⟩
    · exact ha
    · have lt := gate_before h.1.1 hv
      omega
  obtain ⟨a,ha,ea⟩ := aux (c.1 i).1 (by simp [parents])
  obtain ⟨b,hb,eb⟩ := aux (c.1 i).2.1 (by simp [parents])
  exact ⟨a,ha,b,hb,fun e => distinct_pin h i (ea.trans (by rw [e,eb])),ea,eb⟩

theorem first_split (h : least c A p S) (he : essential A p S) (ha : 2 ≤ A.card)
    (inside : ∀ t ∈ S, cube A p t) (o : OneTest A p S)
    (hg : g ≤ A.card) (i : Fin g) (hi : i.val = 0) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ∃ f : Op,
      LinearTail c ∧ Ready c 1 A (overwrite a b f) := by
  obtain ⟨a,ha',b,hb,ne,ea,eb⟩ := first_raw h i hi
  have la : Sum.inl a ∈ parents c i := by simp [parents,ea]
  have lb : Sum.inl b ∈ parents c i := by simp [parents,eb]
  have ev (t) : run c t g i = (c.1 i).2.2 (t a) (t b) := by
    rw [gate_eval h.1.1,ea,eb]; rfl
  have repeated : 2 ≤ degree c (.inl a) ∨ 2 ≤ degree c (.inl b) := by
    by_contra! hn
    obtain ⟨x,hx,y,hy,cy,eq,ho⟩ := o a ha' b hb ne (c.1 i).2.2
    apply hy
    apply (h.1.2 y cy).mp
    have same : eval c x = eval c y := by
      apply same_out h.1.1 (output_wire h.1 he ha)
      rintro j ⟨l,hl,hd⟩
      by_cases e : i = j
      · subst j; rw [ev,ev,ho]
      exact (hd (eq l (by rintro rfl; exact not_le.mpr hn.1 (two_uses la hl e))
        (by rintro rfl; exact not_le.mpr hn.2 (two_uses lb hl e)))).elim
    rw [← same]
    exact (h.1.2 x (inside _ hx)).mpr hx
  have aux (u v : Fin n) (hu : u ∈ A) (hne : u ≠ v)
      (h1 : Sum.inl u ∈ parents c i) (h2 : Sum.inl v ∈ parents c i)
      (hd : 2 ≤ degree c (.inl v)) (f : Op) (hf : ∀ t, run c t g i = f (t u) (t v)) :
      LinearTail c ∧ Ready c 1 A (overwrite u v f) := by
    obtain ⟨hl,uniq⟩ := tail_of_branch h he ha hg hi h2 hd
    let w : Fin n → Site n g := Function.update Sum.inl u (node i)
    refine ⟨hl,w,?_,?_⟩
    · intro l _ t
      by_cases e : l = u
      · subst l; simpa [w,onInput,overwrite,node,read] using hf t
      · simp [w,onInput,overwrite,e,read]
    · intro j hj z hz av
      rcases live_pin h hz with ⟨l,hl',rfl⟩|⟨l,rfl⟩
      · have e : l ≠ u := by
          rintro rfl
          exact hne (Sum.inl.inj (uniq j _ h1 hz (by omega)))
        exact ⟨l,hl',by simp [w,e]⟩
      · change l.val < 1 at av
        have el : l = i := by omega
        exact ⟨u,hu,by simp [w,el]⟩
  rcases repeated with h1|h2
  · exact ⟨b,hb,a,ha',ne.symm,fun x y => (c.1 i).2.2 y x,
        aux b a hb ne.symm lb la h1 (fun x y => (c.1 i).2.2 y x) ev⟩
  · exact ⟨a,ha',b,hb,ne,_,aux a b ha' ne la lb h2 _ ev⟩

end
end MCSP613.NoProof
