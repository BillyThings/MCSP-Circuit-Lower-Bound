import MCSP613.GroupsGeo
import MCSP613.SmallNoThird
import MCSP613.SmallYesPatterns

/-! The three marks with distances 1,3,4 live on four axes. The two
antipodes disagree on every axis. A private pair can be ruled out by
flipping just its two pins, even at the adjacent marks. -/
namespace MCSP613.NoProof
noncomputable section
open Finset SmallYes
open scoped Classical
variable {n : ℕ} {x y z : Address n}

theorem geo134_size (hxy : hd x y = 1) (hxz : hd x z = 3) (hyz : hd y z = 4) :
    (spread x y z).card = 4 := by
  have eq := spread_card x y z
  omega

theorem geo134_axes (hxy : hd x y = 1) (hxz : hd x z = 3) (hyz : hd y z = 4) :
    spread x y z = diff y z := by
  symm
  apply eq_of_subset_of_card_le
  · intro i hi
    have he := (mem_diff y z i).mp hi
    by_cases h : x i = y i
    · exact mem_filter.mpr ⟨mem_univ _,Or.inr (fun hz => he (h.symm.trans hz))⟩
    exact mem_filter.mpr ⟨mem_univ _,Or.inl h⟩
  · rw [geo134_size hxy hxz hyz]
    exact hyz.ge

theorem geo134_split (hxy : hd x y = 1) (hxz : hd x z = 3) (hyz : hd y z = 4) :
    ∃ i j k l : Fin n, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      spread x y z = {i,j,k,l} ∧ diff x y = {i} ∧ diff x z = {j,k,l} := by
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (diff x y).card = 1 from hxy)
  obtain ⟨j,k,l,hjk,hjl,hkl,hj⟩ := card_eq_three.mp (show (diff x z).card = 3 from hxz)
  have h : spread x y z = diff x y ∪ diff x z := by ext; simp [spread]
  have eq : spread x y z = {i,j,k,l} := by rw [h,hi,hj]; ext t; simp; tauto
  have ne : i ∉ diff x z := by
    intro he
    have hu : diff x y ⊆ diff x z := by rw [hi]; exact singleton_subset_iff.mpr he
    have hc := geo134_size hxy hxz hyz
    rw [h,union_eq_right.mpr hu] at hc
    change (diff x z).card = 3 at hxz
    omega
  simp [hj] at ne
  exact ⟨i,j,k,l,ne.1,ne.2.1,ne.2.2,hjk,hjl,hkl,eq,hi,hj⟩

private theorem geo_two_bits (a b c : Bool) (h : a ≠ b) (h' : c ≠ b) : a = c :=
  (Bool.eq_not_of_ne h).trans (Bool.eq_not_of_ne h').symm

theorem geo134_one (hxy : hd x y = 1) (hxz : hd x z = 3) (hyz : hd y z = 4) :
    OneTest (spread x y z) x {x,y,z} := by
  intro i hi j hj hij f
  let A := spread x y z
  let S : Finset (Address n) := {x,y,z}
  have H := spread_inside x y z
  have yc := H y (by simp)
  have zc := H z (by simp)
  have d (a) (ha : a ∈ A) : y a ≠ z a := (mem_diff y z a).mp (geo134_axes hxy hxz hyz ▸ ha)
  have di := d i hi
  have dj := d j hj
  have far (a : Fin n) : flip a z ∉ S := by
    have hx : 2 ≤ hd z x := by rw [hd_symm,hxz]; decide
    have hy : 2 ≤ hd z y := by rw [hd_symm,hyz]; decide
    simp [S,geo_apart hx,geo_apart hy,geo_flip_ne]
  have both : flip i (flip j y) ∉ S := by
    have h : hd y (flip i (flip j y)) = 2 := by
      have hi' : i ∉ diff y (flip j y) := by simp [flip,flipAt,hij]
      change (diff y (flip i (flip j y))).card = 2
      rw [diff_flip_insert hi',card_insert_of_not_mem hi']
      exact congrArg (· + 1) (geo_hd_flip j y)
    have nhx : flip i (flip j y) ≠ x := by
      intro e; rw [e,hd_symm,hxy] at h; contradiction
    have nhy := geo_ne (by rw [h]; decide : 0 < hd y (flip i (flip j y)))
    have nhz : flip i (flip j y) ≠ z := by
      intro e; rw [e,hyz] at h; contradiction
    simp [S,nhx,nhy.symm,nhz]
  apply Classical.byContradiction
  intro bad
  have keep (t) (ht : t ∈ S) (u) (hu : u ∉ S) (hc : cube A x u)
      (hs : ∀ l, l ≠ i → l ≠ j → t l = u l) : f (t i) (t j) ≠ f (u i) (u j) :=
    fun e => bad ⟨t,ht,u,hu,hc,hs,e⟩
  have yz := keep y (by simp [S]) _ both (flip_in (flip_in yc hj) hi)
    (fun l li lj => by simp [flip,flipAt,li,lj])
  have zi := keep z (by simp [S]) _ (far i) (flip_in zc hi)
    (fun l li _ => by simp [flip,flipAt,li])
  have zj := keep z (by simp [S]) _ (far j) (flip_in zc hj)
    (fun l _ lj => by simp [flip,flipAt,lj])
  have yz' : f (y i) (y j) ≠ f (z i) (z j) := by
    simpa [flip,flipAt,hij,hij.symm,← Bool.eq_not_of_ne di.symm,← Bool.eq_not_of_ne dj.symm] using yz
  have eqi : f (y i) (y j) = f (flip i y i) (flip i y j) := by
    apply geo_two_bits _ (f (z i) (z j)) _ yz'
    simpa [flip,flipAt,hij,hij.symm,← Bool.eq_not_of_ne di.symm,← Bool.eq_not_of_ne dj] using zj.symm
  have eqj : f (y i) (y j) = f (flip j y i) (flip j y j) := by
    apply geo_two_bits _ (f (z i) (z j)) _ yz'
    simpa [flip,flipAt,hij,hij.symm,← Bool.eq_not_of_ne di,← Bool.eq_not_of_ne dj.symm] using zi.symm
  have memy (a) (ha : a ∈ A) (h : a = i ∨ a = j)
      (e : f (y i) (y j) = f (flip a y i) (flip a y j)) : flip a y = x := by
    apply Classical.byContradiction; intro hn
    have hu : flip a y ∉ S := by
      have hz : 2 ≤ hd y z := by omega
      simp [S,hn,geo_flip_ne,geo_apart hz]
    exact keep y (by simp [S]) _ hu (flip_in yc ha)
      (fun l li lj => by rcases h with rfl|rfl <;> simp [flip,flipAt,li,lj]) e
  have he := congrFun ((memy i hi (Or.inl rfl) eqi).trans (memy j hj (Or.inr rfl) eqj).symm) i
  simp [flip,flipAt,hij] at he

theorem d134_from_canonical
    (canonical : ∀ (A : Finset (Fin n)) (x y z : Address n) (i j k l : Fin n),
      i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      A = {i,j,k,l} → diff x y = {i} → diff x z = {j,k,l} → ThirdTest A x {x,y,z})
    (H : ∀ {A : Finset (Fin n)} {p : Address n} {S : Finset (Address n)},
      4 ≤ A.card → (∀ t ∈ S, cube A p t) → essential A p S →
      OneTest A p S → ThirdTest A p S → ¬hasGen A p S)
    (x y z : Address n) (hxy : hd x y = 1) (hxz : hd x z = 3) (hyz : hd y z = 4) :
    ¬ Yes n (marked {x,y,z}) := by
  intro hy
  have hm := geo134_size hxy hxz hyz
  have hc := spread_inside x y z
  have essential_on (A) (cov : ∀ t ∈ ({x,y,z} : Finset _), cube A x t) :
      essential A x {x,y,z} := geo_essential_three (by omega) cov
  have hg := restrict_to (full_gen hy x) (subset_univ (spread x y z)) (by omega) essential_on hc
  obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,ha,hy,hz⟩ := geo134_split hxy hxz hyz
  exact H hm.ge hc (essential_on _ hc) (geo134_one hxy hxz hyz)
    (canonical _ x y z i j k l hij hik hil hjk hjl hkl ha hy hz) hg

end
end MCSP613.NoProof
