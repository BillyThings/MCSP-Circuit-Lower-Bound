import MCSP613.SmallNoBasic
import MCSP613.GroupsMetric

/-! Geometry of sparse supports. Pinning only common coordinates yields
the varying subcube. All three-point supports lack nonzero translation
symmetry. A distant pair has no translation of weight at most 3. -/
namespace MCSP613.NoProof
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ} {x y z p : Address n} {S : Finset (Address n)} {A : Finset (Fin n)}

theorem full_gen (h : Yes n (marked S)) (p : Address n) :
    hasGen univ p S := by
  obtain ⟨d,hd,he⟩ := h
  refine ⟨n,by simp,d,hd,?_⟩
  intro x _
  rw [he]
  simp [marked]

theorem restrict_to (h : hasGen A p S) {B : Finset (Fin n)} (hb : B ⊆ A)
    (many : 2 ≤ B.card) (essential_on : ∀ C, (∀ x ∈ S, cube C p x) → essential C p S)
    (cover : ∀ x ∈ S, cube B p x) : hasGen B p S := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hsub : A ⊆ B
    · rwa [Subset.antisymm hb hsub]
    obtain ⟨i,hi,hnot⟩ := not_subset.mp hsub
    have hbig := many.trans (card_le_card hb)
    have he : essential A p S := essential_on A (fun t ht a ha =>
      cover t ht a (fun ha' => ha (hb ha')))
    have hgen := pin h he hbig hi S (fun _ _ => Iff.rfl)
    exact ih _ (erase_ssubset hi) hgen (subset_erase.mpr ⟨hb,hnot⟩)

theorem geo_flip_ne (i : Fin n) (x : Address n) : flip i x ≠ x := by
  intro e
  have := congrFun e i
  simp [flip,flipAt] at this

theorem geo_hd_flip (i : Fin n) (x : Address n) : hd x (flip i x) = 1 := by
  have eq : univ.filter (fun j => x j ≠ flip i x j) = {i} := by
    ext j
    by_cases h : j = i <;> simp [flip,flipAt,h]
  rw [hd,eq,card_singleton]

theorem geo_essential_three (hxz : 2 ≤ hd x z) (cover : ∀ t ∈ ({x,y,z} : Finset _), cube A p t) :
    essential A p {x,y,z} := by
  intro i _
  have fxz : flip i x ≠ z := by
    intro e; rw [← e,geo_hd_flip] at hxz; omega
  by_cases h : flip i x = y
  · have fzx : flip i z ≠ x := by
      intro e; rw [← e,hd_symm,geo_hd_flip] at hxz; omega
    have fzy : flip i z ≠ y := by
      intro e
      have eq : z = x := by
        funext j
        have h' := congrFun (e.trans h.symm) j
        by_cases hj : j = i <;> simpa [flip,flipAt,hj] using h'
      rw [eq,hd] at hxz; simp at hxz
    exact ⟨z,by simp,cover _ (by simp),by simp [fzx,fzy,geo_flip_ne]⟩
  · exact ⟨x,by simp,cover _ (by simp),by simp [fxz,h,geo_flip_ne]⟩

theorem geo_translate_dist (a b x : Address n) : hd x (triple a b x) = hd a b := by
  unfold hd
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,triple,combine]
  cases x i <;> cases a i <;> cases b i <;> decide

def spread (x y z : Address n) : Finset (Fin n) :=
  univ.filter (fun j => x j ≠ y j ∨ x j ≠ z j)

theorem spread_card (x y z : Address n) :
    hd x y + hd x z + hd y z = 2 * (spread x y z).card := by
  unfold hd spread
  have to_sum (p : Fin n → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ i : Fin n, if p i then 1 else 0 := by rw [sum_boole,Nat.cast_id]
  rw [to_sum,to_sum,to_sum,to_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases x i <;> cases y i <;> cases z i <;> norm_num


theorem spread_inside (x y z : Address n) :
    ∀ t ∈ ({x,y,z} : Finset _), cube (spread x y z) x t := by
  intro t ht j hj
  simp [spread] at hj
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · rfl
  · exact hj.1.symm
  · exact hj.2.symm

private theorem geo_var (a b v : Bool) (h : a ≠ b) : a = v ∨ b = v := by
  cases a <;> cases b <;> cases v <;> simp_all

theorem spread_varies (x y z : Address n) (i) (hi : i ∈ spread x y z) (b : Bool) :
    ∃ t ∈ ({x,y,z} : Finset _), t i = b := by
  rcases (mem_filter.mp hi).2 with h|h
  · rcases geo_var _ _ b h with e|e
    · exact ⟨x,by simp,e⟩
    · exact ⟨y,by simp,e⟩
  · rcases geo_var _ _ b h with e|e
    · exact ⟨x,by simp,e⟩
    · exact ⟨z,by simp,e⟩

theorem geo_ne {x y : Address n} (h : 0 < hd x y) : x ≠ y := by
  intro e
  simp [hd,e] at h

theorem geo_three_asym (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a b : Address n) (ne : a ≠ b) :
    ∃ t ∈ ({x,y,z} : Finset _), triple a b t ∉ ({x,y,z} : Finset _) := by
  let T := triple a b
  have inv : Function.Involutive T := by
    intro t
    funext i
    simp only [T,triple,combine]; cases a i <;> cases b i <;> cases t i <;> rfl
  have mov (t) : T t ≠ t := by
    intro h
    have eq : hd t (T t) = hd a b := geo_translate_dist _ _ _
    rw [h] at eq
    have := hd_positive ne
    rw [show hd t t = 0 by simp [hd]] at eq
    rw [← eq] at this
    omega
  apply Classical.byContradiction; intro hall; push_neg at hall
  have ht (t) (h : t ∈ ({x,y,z} : Finset _)) : T t = x ∨ T t = y ∨ T t = z := by
    simpa only [mem_insert,mem_singleton] using hall t h
  rcases ht x (by simp) with e|e|e
  · exact mov x e
  · rcases ht z (by simp) with h|h|h
    · exact yz (((inv z).symm.trans ((congrArg T h).trans e)).symm)
    · exact xz (inv.injective (e.trans h.symm))
    · exact mov z h
  · rcases ht y (by simp) with h|h|h
    · exact yz ((inv y).symm.trans ((congrArg T h).trans e))
    · exact mov y h
    · exact xy (inv.injective (e.trans h.symm))

theorem geo_apart (h : 2 ≤ hd x y) (i : Fin n) : flip i x ≠ y := by
  intro e
  rw [← e,geo_hd_flip] at h
  omega

theorem spread_hard (hxy : 2 ≤ hd x y) (hxz : 2 ≤ hd x z) (hyz : 2 ≤ hd y z) :
    Hard (spread x y z) x {x,y,z} := by
  have cnt := spread_card x y z
  refine ⟨by omega,(card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _),
    spread_inside x y z,spread_varies x y z,?_,?_⟩
  · intro t ht i _
    have hyx : 2 ≤ hd y x := by rwa [hd_symm]
    have hzx : 2 ≤ hd z x := by rwa [hd_symm]
    have hzy : 2 ≤ hd z y := by rwa [hd_symm]
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · simp [geo_flip_ne,geo_apart hxy,geo_apart hxz]
    · simp [geo_flip_ne,geo_apart hyx,geo_apart hyz]
    · simp [geo_flip_ne,geo_apart hzx,geo_apart hzy]
  · intro a b ne _
    exact geo_three_asym (geo_ne (by omega)) (geo_ne (by omega)) (geo_ne (by omega)) a b ne


def pairAxes (x y : Address n) := univ.filter fun i => x i ≠ y i

theorem geo_pair_hard (hf : 4 ≤ hd x y) : Hard (pairAxes x y) x {x,y} := by
  refine ⟨le_trans (by decide : 3 ≤ 4) hf,card_le_two.trans (by decide),?_,?_,?_,?_⟩
  · intro t ht j hj
    simp [pairAxes] at hj
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · rfl
    · exact hj.symm
  · intro i hi b
    rcases geo_var _ _ b (mem_filter.mp hi).2 with e|e
    · exact ⟨x,by simp,e⟩
    · exact ⟨y,by simp,e⟩
  · intro t ht i _
    have hxy : 2 ≤ hd x y := by omega
    have hyx : 2 ≤ hd y x := by rwa [hd_symm]
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · simp [geo_flip_ne,geo_apart hxy]
    · simp [geo_flip_ne,geo_apart hyx]
  · intro a b hab ha
    refine ⟨x,by simp,?_⟩
    intro ht
    have dist := geo_translate_dist a b x
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with e|e
    · rw [e,show hd x x = 0 by simp [hd]] at dist
      have := hd_positive hab
      omega
    · rw [e] at dist
      omega

theorem hard_essential (nonempty : S.Nonempty) (hard : Hard A p S)
    (C : Finset (Fin n)) (cover : ∀ t ∈ S, cube C p t) : essential C p S := by
  intro i hi
  obtain ⟨t,ht⟩ := nonempty
  refine ⟨t,ht,cover t ht,?_⟩
  by_cases ha : i ∈ A
  · exact hard.sharp _ ht i ha
  intro h
  have he := hard.inside _ h i ha
  have hv := hard.inside _ ht i ha
  simp [flip,flipAt,hv] at he

theorem geo_pair_no
    (h : ∀ {A : Finset (Fin n)} {p : Address n} {S : Finset (Address n)}, Hard A p S → ¬hasGen A p S)
    (hf : 4 ≤ hd x y) (ha : pairAxes x y ⊆ A) (hg : hasGen A x {x,y}) : False := by
  have hard := geo_pair_hard hf
  exact h hard (restrict_to hg ha (by have := hard.many; omega)
    (hard_essential (by simp) hard) hard.inside)

theorem geo_three_no
    (h : ∀ {A : Finset (Fin n)} {p : Address n} {S : Finset (Address n)}, Hard A p S → ¬hasGen A p S)
    (hxy : 2 ≤ hd x y) (hxz : 2 ≤ hd x z) (hyz : 2 ≤ hd y z)
    (hy : Yes n (marked {x,y,z})) : False := by
  have hard := spread_hard hxy hxz hyz
  exact h hard (restrict_to (full_gen hy x) (subset_univ _) (by have := hard.many; omega)
    (hard_essential (by simp) hard) hard.inside)

theorem smallNo_of_hard (hn : 112 ≤ n)
    (h : ∀ {A : Finset (Fin n)} {p : Address n} {S : Finset (Address n)}, Hard A p S → ¬hasGen A p S)
    (d134 : ∀ x y z : Address n, hd x y = 1 → hd x z = 3 → hd y z = 4 →
        ¬ Yes n (marked {x,y,z})) : SmallNo n := by
  refine ⟨?_,?_,?_,d134,?_⟩
  · intro x y hxy hy
    exact geo_pair_no h hxy (subset_univ _) (full_gen hy x)
  · intro x y z hxy hxz hyz
    exact geo_three_no (x := x) (y := y) (z := z) h (by omega) (by omega) (by omega)
  · intro x y z hxy hxz hyz
    exact geo_three_no (x := x) (y := y) (z := z) h (by omega) (by omega) (by omega)
  · rintro x y z hfar ⟨i,hxz,hxy⟩ hy
    have he : essential univ x {x,y,z} := geo_essential_three (by omega) (by simp [cube])
    have hcard : 2 ≤ (univ : Finset (Fin n)).card := by simp; omega
    have hg : hasGen (univ.erase i) x {x,z} := by
      refine pin (full_gen hy x) he hcard (mem_univ i) _ ?_
      intro t ht
      have ne : t ≠ y := by
        intro e
        exact hxy ((ht i (by simp)).symm.trans (congrFun e i))
      simp [ne]
    have hsub : pairAxes x z ⊆ univ.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun e => (mem_filter.mp hj).2 (by rwa [e]),mem_univ _⟩
    exact geo_pair_no h hfar hsub hg

end
end MCSP613.NoProof
