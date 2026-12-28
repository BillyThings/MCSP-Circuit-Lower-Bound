import MCSP613.SmallYesNo134General

/-! Canonical 1,3,4 collision on four arbitrary address coordinates. -/
namespace MCSP613.NoProof
noncomputable section
open Finset Check134 SmallYes
open scoped Classical
variable {n : ℕ}

theorem third134 (A : Finset (Fin n)) (x y z : Address n) (i j k l : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) (ha : A = {i,j,k,l}) (hy : SmallYes.diff x y = {i})
    (hz : SmallYes.diff x z = {j,k,l}) : ThirdTest A x {x,y,z} := by
  let e : C → Fin n
    | .a => i
    | .b => j
    | .c => k
    | .d => l
  have he : Function.Injective e := by
    intro u v h
    cases u <;> cases v <;> simp [e,hij,hik,hil,hjk,hjl,hkl,
      hij.symm,hik.symm,hil.symm,hjk.symm,hjl.symm,hkl.symm] at h ⊢
  have cover (m) (hm : m ∈ A) : ∃ v, e v = m := by
    simp only [ha,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact ⟨.a,rfl⟩
    · exact ⟨.b,rfl⟩
    · exact ⟨.c,rfl⟩
    · exact ⟨.d,rfl⟩
  let word := fun (w : Check134.W) (m : Fin n) => xor (x m) (if m = i then w.a else if m = j then w.b
    else if m = k then w.c else if m = l then w.d else false)
  have hw (t) : reflects x e (word t) t := by
    intro v
    cases v <;> simp [word,e,signed,Check134.get,hij.symm,hik.symm,hil.symm,hjk.symm,hjl.symm,hkl.symm]
  have hc (t) : cube A x (word t) := by
    intro m hm
    simp [ha] at hm
    simp [word,hm]
  have inj : Function.Injective word := by
    intro t u h
    have hget (v) : Check134.get t v = Check134.get u v := by
      have e' : signed x e v (Check134.get t v) = signed x e v (Check134.get u v) :=
        (hw t v).symm.trans ((congrFun h (e v)).trans (hw u v))
      unfold signed at e'
      cases hh : x (e v) <;> simp [hh] at e' <;> exact e'
    have h1 := hget .a
    have h2 := hget .b
    have h3 := hget .c
    have h4 := hget .d
    cases t; cases u; simp [Check134.get] at h1 h2 h3 h4 ⊢
    tauto
  have eqX : word Check134.X = x := by
    funext m; simp [word,Check134.X]
  have hx (u v : Bool) : (¬u = xor u v) ↔ v = true := by cases u <;> cases v <;> decide
  have eqY : word Check134.Y = y := by
    apply diff_inj x
    rw [hy]
    ext m
    simp [word,Check134.Y,hx]
  have eqZ : word Check134.Z = z := by
    apply diff_inj x
    rw [hz]
    ext m
    by_cases h : m = i
    · subst m
      simp [word,Check134.Z,hij,hik,hil]
    simp [word,Check134.Z,h,hx]
  apply third_general A x _ e he cover word hw hc
  intro t
  simp only [Check134.positive,mem_insert,mem_singleton]
  rw [← eqX,← eqY,← eqZ]
  simp only [inj.eq_iff]

end
end MCSP613.NoProof
