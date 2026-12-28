import MCSP613.SmallYesNo134Lift
import MCSP613.SmallYesPatterns

/-! Transport the collision through signed coordinate renamings,
including the two intermediate overwrites. -/
namespace MCSP613.NoProof.Check134
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ}

def signed (x : Address n) (e : C → Fin n) (v : C) (b : Bool) := xor (x (e v)) b

def normal (x : Address n) (e : C → Fin n) (i j : C) (f : Op) : Op :=
  fun u v => signed x e i (f (signed x e i u) (signed x e j v))

def reflects (x : Address n) (e : C → Fin n) (r : Address n) (w : W) :=
  ∀ i, r (e i) = signed x e i (get w i)

theorem reflected_update (x : Address n) {e : C → Fin n} (he : Function.Injective e)
    (i j : C) (f : Op) (r : Address n) (F : W → W) (t : W)
    (h : reflects x e r (F t)) :
    reflects x e (overwrite (e i) (e j) f r) (next F i j (normal x e i j f) t) := by
  intro v
  by_cases hv : v = i
  · subst v
    simp only [overwrite,Function.update_self,next,get_set,if_pos,h i,h j,normal]
    simp [signed,← Bool.xor_assoc]
  · have hne : e v ≠ e i := fun h => hv (he h)
    simpa only [overwrite,Function.update_of_ne hne,next,get_set,if_neg hv] using h v

theorem third_general (A : Finset (Fin n)) (x : Address n) (S : Finset (Address n))
    (e : C → Fin n) (he : Function.Injective e) (ha : ∀ i ∈ A, ∃ v, e v = i)
    (word : W → Address n) (hw : ∀ t, reflects x e (word t) t)
    (hc : ∀ t, cube A x (word t)) (hs : ∀ t, word t ∈ S ↔ positive t) :
    ThirdTest A x S := by
  intro i hi j hj hij f l hl r hr hlr h p hp q hq hpq k
  obtain ⟨i,rfl⟩ := ha _ hi
  obtain ⟨j,rfl⟩ := ha _ hj
  obtain ⟨l,rfl⟩ := ha _ hl
  obtain ⟨r,rfl⟩ := ha _ hr
  obtain ⟨p,rfl⟩ := ha _ (mem_erase.mp hp).2
  obtain ⟨q,rfl⟩ := ha _ (mem_erase.mp hq).2
  have ne {m o : C} (h : e m ≠ e o) : m ≠ o := fun eq => h (congrArg e eq)
  let f' := normal x e i j f
  let h' := normal x e l r h
  let k' := fun a b => k (signed x e p a) (signed x e q b)
  let F := next id i j f'
  let G := next F l r h'
  obtain ⟨t,ht,u,hu,hv,hk⟩ := canonical i j (ne hij) f' l r (ne hlr) h'
    p q (ne (mem_erase.mp hp).1) (ne (mem_erase.mp hq).1) (ne hpq) k'
  have refl (w : W) : reflects x e
      (overwrite (e l) (e r) h (overwrite (e i) (e j) f (word w))) (G w) :=
    reflected_update x he l r h _ F w (reflected_update x he i j f _ id w (hw w))
  refine ⟨word t,(hs _).mpr ht,word u,fun hh => hu ((hs _).mp hh),hc _,?_,?_⟩
  · intro v hvm hvp hvq
    obtain ⟨v,rfl⟩ := ha _ (mem_erase.mp hvm).2
    rw [refl t v,refl u v]
    exact congrArg _ (hv v (ne (mem_erase.mp hvm).1) (ne hvp) (ne hvq))
  · rw [refl t p,refl t q,refl u p,refl u q]; exact hk

end
end MCSP613.NoProof.Check134
