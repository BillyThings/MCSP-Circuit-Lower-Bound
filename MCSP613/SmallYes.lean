import MCSP613.SmallYesRich

/-! Combining the positive generators with the small-support exclusions
produces the two contexts on every permitted restriction. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ} {s : Finset (Address n)}

namespace SmallYes

private theorem xnor (hn : 3 ≤ n) (x y u v : Address n) (hu : u ∉ s) (hv : v ∉ s)
    (h1 : 0 < hd x u) (h2 : 0 < hd x v) (h3 : 0 < hd y u) (h4 : 0 < hd y v)
    (hpair : hd u v ≤ 3) (hquad : Yes n (marked {x,y,u,v}))
    (hx : ¬Yes n (marked {x,u,v})) (hy : ¬Yes n (marked {y,u,v})) :
    Context s x y true := by
  refine ⟨{u,v},?_,?_,?_,pair_yes hn u v hpair,hx,hy,iff_of_true hquad rfl⟩
  · simp [hu,hv]
  · simp [hd_neq h1,hd_neq h2]
  · simp [hd_neq h3,hd_neq h4]

private theorem negative_134 (no : SmallNo n) (x u v : Address n)
    (h : hd x u = 1 ∧ hd u v = 3 ∨ hd x u = 3 ∧ hd u v = 1)
    (hf : hd x v = 4) : ¬ Yes n (marked {x,u,v}) := by
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · have hh := no.d134 u x v (by rw [hd_rev,h1]) h2 hf
    rwa [insert_comm x u]
  · have hh := no.d134 u v x h2 (by rw [hd_rev,h1]) (by rw [hd_rev,hf])
    rwa [insert_comm x u,pair_comm x v]

private theorem one_flip {x y : Address n} {i : Fin n} (h : diff x y = {i}) : y = flip i x := by
  apply diff_inj x
  rw [h,diff_flip_insert (by simp),diff_self]
  rfl

theorem odd_context (hn : 3 ≤ n) (no : SmallNo n) (rich : Rich s) (x y : Address n)
    (h : hd x y = 1 ∨ hd x y = 3) : Context s x y true := by
  obtain ⟨u,v,hs,hxu,hyv,huv,htrans,hdis⟩ := fresh rich x y (4 - hd x y) (by omega)
  have hu := (hs (by omega)).1
  have hv := (hs (by omega)).2
  have huv' : hd u v = hd x y := congrArg Finset.card huv
  have hxv : hd x v = 4 := by
    rw [bridge_hd x y v (by rw [← htrans]; exact hdis)]
    omega
  have hyu : hd y u = 4 := by
    rw [bridge_hd y x u (by rw [diff_comm y]; exact hdis),hd_rev y]
    omega
  refine xnor hn x y u v hu hv (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    (negative_134 no x u v (by omega) hxv) ?_
  · rcases h with h|h
    · obtain ⟨i,hi⟩ := card_eq_one.mp (show (diff x y).card = 1 from h)
      have hy := one_flip hi
      have hv' := one_flip (huv.trans hi)
      have hn' : i ∉ diff x u := (disjoint_left.mp hdis (by simp [hi]))
      rw [hy,hv',insert_comm (flip i x) u]
      exact free_bit hn x u (by omega) i hn'
    · obtain ⟨i,hi⟩ := card_eq_one.mp (show (diff x u).card = 1 by
        change hd x u = 1
        omega)
      have hu' := one_flip hi
      have hv' := one_flip (htrans.symm.trans hi)
      have hn' : i ∉ diff x y := disjoint_left.mp hdis.symm (by simp [hi])
      rw [hu',hv']
      exact free_bit hn x y (by omega) i hn'
  · rw [pair_comm u v]
    apply negative_134 no y v u _ hyu
    rw [hd_rev v u]; omega

theorem two_context (hn : 3 ≤ n) (no : SmallNo n) (rich : Rich s) (x y : Address n)
    (h : hd x y = 2) : Context s x y true := by
  obtain ⟨i,j,hij,hxy⟩ := card_eq_two.mp (show (diff x y).card = 2 from h)
  obtain ⟨k,hk,hu,hv⟩ := rich (flip i x) (flip i y) {i,j} (by simp [hij])
  have hki : k ≠ i := fun hh => hk (by simp [hh])
  have hkj : k ≠ j := fun hh => hk (by simp [hh])
  let u := flip k (flip i x)
  let v := flip k (flip i y)
  have near (a : Address n) : diff a (flip k (flip i a)) = {k,i} := by
    have he : diff a (flip i a) = {i} := by
      rw [diff_flip_insert (by simp),diff_self]
      rfl
    rw [diff_flip_insert (by rw [he]; simp [hki]),he]
  have across (a b : Address n) (he : diff a b = {i,j}) :
      diff a (flip k (flip i b)) = {k,j} := by
    have ha : diff a (flip i b) = {j} := by
      rw [diff_flip_erase (by simp [he]),he,erase_insert (by simp [hij])]
    rw [diff_flip_insert (by rw [ha]; simp [hkj]),ha]
  have hvx : diff x v = {k,j} := across _ _ hxy
  have huy : diff y u = {k,j} := across _ _ (by rw [diff_comm,hxy])
  have h1 : hd x u = 2 := by change (diff x u).card = 2; rw [near]; simp [hki]
  have h2 : hd x v = 2 := by change (diff x v).card = 2; rw [hvx]; simp [hkj]
  have h3 : hd y u = 2 := by change (diff y u).card = 2; rw [huy]; simp [hkj]
  have h4 : hd y v = 2 := by change (diff y v).card = 2; rw [near]; simp [hki]
  have h5 : hd u v = 2 := by
    change (diff u v).card = 2
    unfold u v
    rw [diff_flip_both,diff_flip_both]
    exact h
  exact xnor hn x y u v hu hv (by omega) (by omega) (by omega) (by omega) (by omega)
    (parity_quad hn x y u v i j k hij hki.symm hkj.symm hxy (near _) hvx)
    (no.d222 x u v h1 h2 h5) (no.d222 y u v h3 h4 h5)

end SmallYes

open SmallYes in
theorem witnesses_exist (hn : 112 ≤ n) (no : SmallNo n) (s : Finset (Address n))
    (rich : Rich s) : Witnesses s := by
  refine ⟨SmallYes.singleton_yes,far_addr rich,?_⟩
  intro x y hne h k
  cases k with
  | false => exact nor_context no rich x y hne h
  | true =>
    by_cases he : hd x y = 2
    · exact two_context (by omega) no rich x y he
    have := hd_pos hne
    exact odd_context (by omega) no rich x y (by omega)

end
end MCSP613
