import MCSP613
import FourCheck520

/-! Lift a certified four-coordinate collision exclusion into a negative
instance in the original full generator model. -/
namespace FourYes520
noncomputable section
open Finset MCSP613 MCSP613.NoProof
open scoped Classical
variable {n : ℕ}

/-- OneTest against the second projection forces each coordinate to
matter. Outside the four-coordinate cube every single flip leaves S. -/
theorem essential_everywhere (A : Finset (Fin n)) (x : Address n)
    (S : Finset (Address n)) (ha : A.card = 4) (inside : ∀ t ∈ S, cube A x t)
    (hne : S.Nonempty) (o : OneTest A x S) :
    ∀ C, (∀ t ∈ S, cube C x t) → essential C x S := by
  intro C hc i _
  by_cases hi : i ∈ A
  · obtain ⟨j,hj⟩ := card_pos.mp
      (show 0 < (A.erase i).card by rw [card_erase_of_mem hi, ha]; decide)
    obtain ⟨ji,hj⟩ := mem_erase.mp hj
    obtain ⟨t,ht,u,hu,_,off,eq⟩ := o i hi j hj ji.symm (fun _ b => b)
    have agree (l) (hl : l ≠ i) : t l = u l := by
      by_cases h : l = j
      · subst l; exact eq
      exact off l hl h
    have ne : t i ≠ u i := by
      intro h
      have e : t = u := by
        funext l
        by_cases hl : l = i
        · subst l; exact h
        exact agree l hl
      exact hu (e ▸ ht)
    have flip_eq : MCSP613.flip i t = u := by
      funext l
      by_cases hl : l = i
      · subst l; simp [MCSP613.flip,flipAt,← Bool.eq_not_of_ne ne.symm]
      simpa [MCSP613.flip,flipAt,hl] using agree l hl
    exact ⟨t,ht,hc t ht,by rwa [flip_eq]⟩
  · obtain ⟨t,ht⟩ := hne
    refine ⟨t,ht,hc t ht,?_⟩
    intro he
    have bad := (inside _ he i hi).trans (inside _ ht i hi).symm
    simp [MCSP613.flip,flipAt] at bad

theorem reject (A : Finset (Fin n)) (x : Address n) (S : Finset (Address n))
    (ha : A.card = 4) (inside : ∀ t ∈ S, cube A x t) (hne : S.Nonempty)
    (o : OneTest A x S) (h : ThirdTest A x S) : ¬ Yes n (marked S) := by
  have he := essential_everywhere A x S ha inside hne o
  intro hy
  exact not_of_three (by omega : 4 ≤ A.card) inside (he A inside) o h
    (restrict_to (full_gen hy x) (subset_univ A) (by omega) he inside)

open MCSP613.NoProof.Check134

private def words : List W := [
  ⟨false,false,false,false⟩,⟨false,false,false,true⟩,
  ⟨false,false,true,false⟩,⟨false,false,true,true⟩,
  ⟨false,true,false,false⟩,⟨false,true,false,true⟩,
  ⟨false,true,true,false⟩,⟨false,true,true,true⟩,
  ⟨true,false,false,false⟩,⟨true,false,false,true⟩,
  ⟨true,false,true,false⟩,⟨true,false,true,true⟩,
  ⟨true,true,false,false⟩,⟨true,true,false,true⟩,
  ⟨true,true,true,false⟩,⟨true,true,true,true⟩]

private def flag (b : Bool) (t : W) : Bool :=
  same t ⟨true,true,false,false⟩ || same t ⟨true,true,true,false⟩ ||
  same t ⟨false,false,false,true⟩ || same t ⟨true,false,false,true⟩ ||
  (b && (same t ⟨false,false,false,false⟩ || same t ⟨true,true,true,true⟩))

private theorem same_iff (t u : W) : same t u = true ↔ t = u := by
  refine ⟨same_spec,?_⟩
  rintro rfl
  simp [same]

private theorem flag_spec (b : Bool) (t : W) :
    flag b t = true ↔ FourCheck520.positive b t := by
  simp only [flag, Bool.or_eq_true, Bool.and_eq_true, same_iff, FourCheck520.positive]
  tauto

/-- Search for a pair of opposite answers that agree after merging the
two raw operands into the one bit computed by f. This is a separate test
from ThirdTest, which only asks for agreement after three operations. -/
private def oneCheck :=
  allB fun b => allC fun i => allC fun j => decide (i = j) || allO fun f =>
    let F := clear (next id i j f) j
    words.any fun t => flag b t && words.any fun u =>
      !(flag b u) && same (F t) (F u)

set_option maxHeartbeats 8000000 in
theorem one_checked : oneCheck = true := by decide +kernel

theorem one_canonical (b : Bool) (i j : C) (ne : i ≠ j) (f : Op) :
    ∃ t, FourCheck520.positive b t ∧ ∃ u, ¬FourCheck520.positive b u ∧
      (∀ v, v ≠ i → v ≠ j → get t v = get u v) ∧
      f (get t i) (get t j) = f (get u i) (get u j) := by
  have h := allC_spec (allC_spec (allB_spec one_checked b) i) j
  simp only [ne,decide_false,Bool.false_or] at h
  have hit := allO_spec h f
  obtain ⟨t,_,ht⟩ := List.any_eq_true.mp hit
  obtain ⟨hp,hu⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨u,_,hu⟩ := List.any_eq_true.mp hu
  obtain ⟨hn,he⟩ := Bool.and_eq_true_iff.mp hu
  have eq := same_spec he
  refine ⟨t,(flag_spec b t).mp hp,u,?_,?_,?_⟩
  · intro hpos
    rw [(flag_spec b u).mpr hpos] at hn
    cases hn
  · intro v vi vj
    have ev := congrArg (fun z => get z v) eq
    simpa only [clear,next,get_set,if_neg vj,if_neg vi,id] using ev
  · have ei := congrArg (fun z => get z i) eq
    simpa only [clear,next,get_set,if_neg ne,if_pos,id] using ei

theorem one_general (b : Bool) (A : Finset (Fin n)) (x : Address n) (S : Finset (Address n))
    (e : C → Fin n) (_he : Function.Injective e) (ha : ∀ i ∈ A, ∃ v, e v = i)
    (word : W → Address n) (hw : ∀ t, reflects x e (word t) t)
    (hc : ∀ t, cube A x (word t)) (hs : ∀ t, word t ∈ S ↔ FourCheck520.positive b t) :
    OneTest A x S := by
  intro i hi j hj hij f
  obtain ⟨i,rfl⟩ := ha _ hi
  obtain ⟨j,rfl⟩ := ha _ hj
  have ne : i ≠ j := fun eq => hij (congrArg e eq)
  let f' : Op := fun a d => f (signed x e i a) (signed x e j d)
  obtain ⟨t,ht,u,hu,off,eq⟩ := one_canonical b i j ne f'
  refine ⟨word t,(hs t).mpr ht,word u,fun h => hu ((hs u).mp h),hc u,?_,?_⟩
  · intro v vi vj
    by_cases hv : v ∈ A
    · obtain ⟨v,rfl⟩ := ha _ hv
      have ne' {j₁ j₂ : C} (h : e j₁ ≠ e j₂) : j₁ ≠ j₂ := fun hh => h (congrArg e hh)
      rw [hw t v, hw u v,off v (ne' vi) (ne' vj)]
    exact (hc t v hv).trans (hc u v hv).symm
  · rw [hw t i,hw t j,hw u i,hw u j]
    exact eq

end
end FourYes520
#check FourYes520.reject
#print axioms FourYes520.reject
