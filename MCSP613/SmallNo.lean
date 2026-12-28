import MCSP613.SmallNoSplit
import MCSP613.GroupsSmallNo

/-! Exclusions proved from the two- or three-gate collision tests.
These tests require only one ambiguous pair of assignments for each
possible choice of the leading gates. Later reuse is ruled out by the
pin budget in SmallNoSplit. -/
namespace MCSP613.NoProof
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ} {A : Finset (Fin n)} {p : Address n} {S : Finset (Address n)}

theorem one_of_two (t : TwoTest A p S) : OneTest A p S := by
  intro i hi j hj ne f
  have id' : ∀ x : Address n, overwrite i j (fun a _ => a) x = x := by
    intro x; simp [overwrite]
  simpa only [id'] using t i hi j hj ne (fun a _ => a) i hi j hj ne f

theorem not_of_two (ha : 3 ≤ A.card) (inside : ∀ x ∈ S, cube A p x)
    (he : essential A p S) (t : TwoTest A p S) : ¬ hasGen A p S := by
  rintro ⟨g,hg,c,hc⟩
  obtain ⟨k,hk,d,hd⟩ := minimum_circuit hc
  have low := need hd.1 he (by omega)
  obtain ⟨i,hi,j,hj,ne,f,tail,r⟩ :=
    first_split hd he (by omega) inside (one_of_two t) (hk.trans hg) ⟨0,by omega⟩ rfl
  obtain ⟨a,ha,b,hb,nab,h,hh⟩ := after_collision hd tail le_rfl (by omega : 1 < k) r
  obtain ⟨x,hx,y,hy,hp,hl,hr⟩ := t i hi j hj ne f a ha b hb nab h
  apply hy
  apply (hd.1.2 y hp).mp
  rw [← hh x y (fun l _ => hl l) hr]
  exact (hd.1.2 x (inside _ hx)).mpr hx

theorem not_of_three (ha : 4 ≤ A.card) (inside : ∀ x ∈ S, cube A p x)
    (he : essential A p S) (o : OneTest A p S) (t : ThirdTest A p S) : ¬ hasGen A p S := by
  rintro ⟨g,hg,c,hc⟩
  obtain ⟨k,hk,d,hd⟩ := minimum_circuit hc
  have low := need hd.1 he (by omega)
  obtain ⟨i,hi,j,hj,ne,f,tail,r⟩ :=
    first_split hd he (by omega) inside o (hk.trans hg) ⟨0,by omega⟩ rfl
  obtain ⟨a,hA,b,hb,nab,h,_,r'⟩ := advance hd tail le_rfl (by omega : 1 < k) r
  obtain ⟨l,hl,m,hm,nlm,q,hq⟩ :=
    after_collision hd tail (by decide : 1 ≤ 1+1) (by omega : 1+1 < k) r'
  obtain ⟨x,hx,y,hy,hp,hs⟩ := t i hi j hj ne f a hA b hb nab h l hl m hm nlm q
  apply hy
  apply (hd.1.2 y hp).mp
  rw [← hq x y hs.1 hs.2]
  exact (hd.1.2 x (inside _ hx)).mpr hx

theorem small_no (hn : 112 ≤ n) : SmallNo n :=
  smallNo_of_collisions hn (fun ha hin he t => not_of_two ha hin he t)
    (fun ha hin he o t => not_of_three ha hin he o t)

end
end MCSP613.NoProof
