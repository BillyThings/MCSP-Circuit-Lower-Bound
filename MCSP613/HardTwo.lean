import MCSP613.SmallNoTwo

/-! A direct algebraic collision proof. If the first two compressions
both transmit the private argument on every row, each acts by an
affine change of coordinates. The missing bit pulls back to a nonzero
translation supported on at most three raw coordinates. -/
namespace MCSP613.NoProof
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ} {A : Finset (Fin n)} {p : Address n} {S : Finset (Address n)}
  {i j a b : Fin n} {f h : Op}

def Transmits (f : Op) := ∀ y, f false y ≠ f true y

private theorem formula (hf : Transmits f) (x y : Bool) :
    f x y = xor x (f false y) := by
  cases x <;> simp [Bool.eq_not_of_ne (Ne.symm (hf y))]

private theorem involution (hf : Transmits f) (hij : i ≠ j) (t : Address n) :
    overwrite i j f (overwrite i j f t) = t := by
  funext k
  by_cases hk : k = i
  · subst k
    simp only [overwrite,Function.update_self,Function.update_of_ne (Ne.symm hij)]
    rw [formula hf (f _ _),formula hf (t i),Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  · simp [overwrite,hk]

private theorem trans_affine (hf : Transmits f) : affineOp f := by
  have hun (q : Bool → Bool) (x y z : Bool) :
      q (combine x y z) = combine (q x) (q y) (q z) := by
    cases x <;> cases y <;> cases z <;> simp [combine,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  intro a b c x y z
  rw [formula hf (combine _ _ _),formula hf a,formula hf b,formula hf c,hun (f false)]
  simp only [combine,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

private theorem transform (hf : Transmits f) (i j : Fin n) (x y z : Address n) :
    overwrite i j f (triple x y z) =
      triple (overwrite i j f x) (overwrite i j f y) (overwrite i j f z) := by
  funext k
  by_cases he : k = i
  · subst k; simp [overwrite,triple]; exact trans_affine hf _ _ _ _ _ _
  · simp [overwrite,triple,he]

private theorem overwrite_off (x : Address n) (ha : a ≠ j) (k : Fin n) (hk : k ≠ a) :
    overwrite i j f x k = overwrite i j f (flip a x) k := by
  by_cases h : k = i
  · subst k
    simp [overwrite,flip,flipAt,hk,Ne.symm ha]
  · simp [overwrite,flip,flipAt,h,hk]

private theorem collide_affine (H : Hard A p S) (hi : i ∈ A)
    (hij : i ≠ j) (hf : Transmits f) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hh : Transmits h) :
    ∃ t ∈ S, ∃ u ∉ S, cube A p u ∧ collision a b h (overwrite i j f t) (overwrite i j f u) := by
  let T := fun x => overwrite a b h (overwrite i j f x)
  let Y := overwrite i j f (overwrite a b h (flip b (T p)))
  have he : T Y = flip b (T p) := by
    unfold Y T
    rw [involution hf hij,involution hh hab]
  have neq : p ≠ Y := by
    intro e
    have bb := congrFun ((congrArg T e).trans he) b
    simp [flip,flipAt] at bb
  have supp (k : Fin n) (ki : k ≠ i) (ka : k ≠ a) (kb : k ≠ b) : p k = Y k := by
    simp [Y,T,overwrite,flip,flipAt,ki,ka,kb]
  have hdist : hd p Y ≤ 3 := by
    have sub : univ.filter (fun k => p k ≠ Y k) ⊆ ({i,a,b} : Finset (Fin n)) := by
      intro k hk
      by_contra h
      simp at h
      exact (mem_filter.mp hk).2 (supp k h.1 h.2.1 h.2.2)
    apply (card_le_card sub).trans
    apply (card_insert_le _ _).trans
    have := card_insert_le a ({b} : Finset (Fin n))
    rw [card_singleton] at this
    omega
  obtain ⟨t,ht,hu⟩ := H.asym p Y neq hdist
  have hx (k : Fin n) (hk : k ≠ b) : T t k = T (triple p Y t) k := by
    have ht' : T (triple p Y t) = triple (T p) (T Y) (T t) := by
      unfold T; rw [transform hf,transform hh]
    rw [ht',he]
    simp [triple,flip,flipAt,hk,combine_eq]
  refine ⟨t,ht,triple p Y t,hu,?_,?_,?_⟩
  · intro k hk
    have hy := supp k (fun e => hk (e.symm ▸ hi)) (fun e => hk (e.symm ▸ ha)) (fun e => hk (e.symm ▸ hb))
    rw [triple,← hy,combine_eq,H.inside t ht k hk]
  · intro l hl hl'
    simpa only [T,overwrite,Function.update_of_ne hl] using hx l hl'
  · simpa only [T,overwrite,Function.update_self] using hx a hab


private theorem same_row (f : Op) (v : Bool) (he : f false v = f true v)
    (x y : Bool) : f x v = f y v := by cases x <;> cases y <;> simp [he]

private theorem two_ordered (H : Hard A p S) (hi : i ∈ A) (hj : j ∈ A)
    (hij : i ≠ j) (f : Op) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (h : Op) (haj : a ≠ j) (hbi : b ≠ i) :
    ∃ t ∈ S, ∃ u ∉ S, cube A p u ∧ collision a b h (overwrite i j f t) (overwrite i j f u) := by
  by_cases hf : Transmits f
  · by_cases hh : Transmits h
    · exact collide_affine H hi hij hf ha hb hab hh
    unfold Transmits at hh
    push_neg at hh
    obtain ⟨v,hv⟩ := hh
    obtain ⟨t,ht,he⟩ := H.varies b hb v
    refine ⟨t,ht,flip a t,H.sharp t ht a ha,flip_in (H.inside t ht) ha,?_,?_⟩
    · exact fun l hl _ => overwrite_off t haj l hl
    · rw [← overwrite_off t haj b hab.symm]
      have eq : overwrite i j f t b = v := by simp [overwrite,hbi,he]
      rw [eq]
      exact same_row h v hv _ _
  unfold Transmits at hf
  push_neg at hf
  obtain ⟨v,hv⟩ := hf
  obtain ⟨t,ht,he⟩ := H.varies j hj v
  have eq : overwrite i j f t = overwrite i j f (flip i t) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp only [overwrite,Function.update_self,flip,flipAt,if_neg hij.symm,he]
      exact same_row f v hv _ _
    · exact overwrite_off t hij k hk
  exact ⟨t,ht,flip i t,H.sharp t ht i hi,flip_in (H.inside t ht) hi,
    by rw [eq]; exact ⟨fun _ _ _ => rfl,rfl⟩⟩

theorem hard_two (H : Hard A p S) : TwoTest A p S := by
  intro i hi j hj hij f a ha b hb hab h
  by_cases ok : a ≠ j ∧ b ≠ i
  · exact two_ordered H hi hj hij f ha hb hab h ok.1 ok.2
  have hbj : b ≠ j := by intro e; subst b; exact ok ⟨hab,hij.symm⟩
  have hai : a ≠ i := by intro e; subst a; exact ok ⟨hij,hab.symm⟩
  obtain ⟨t,ht,u,hu,hc,ho,he⟩ := two_ordered H hi hj hij f hb ha hab.symm
    (fun x y => h y x) hbj hai
  exact ⟨t,ht,u,hu,hc,fun k kn km => ho k km kn,he⟩

end
end MCSP613.NoProof
