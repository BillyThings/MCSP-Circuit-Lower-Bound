import MCSP613

/-! Step 5.20. Check the two negative sides of the XOR context at
distance four. Each checked collision pairs a member with a nonmember.
After a collision the remaining updates preserve indistinguishability. -/
namespace FourCheck520
open MCSP613 MCSP613.NoProof
open MCSP613.NoProof.Check134 (W C next clear same allC allO allO_spec
  allC_spec same_spec get get_set signed normal reflects reflected_update)
open MCSP613.NoProof.Check134.C
open Finset
open scoped Classical
variable {n : ℕ}

/-- Bit weights a=1, b=2, c=4, d=8. The common support is 3,7,8,9.
True adds the two opposite endpoints 0 and 15. -/
def positive (b : Bool) (t : W) : Prop :=
  t = ⟨true,true,false,false⟩ ∨ t = ⟨true,true,true,false⟩ ∨
  t = ⟨false,false,false,true⟩ ∨ t = ⟨true,false,false,true⟩ ∨
  (b = true ∧ (t = ⟨false,false,false,false⟩ ∨ t = ⟨true,true,true,true⟩))

/-- A short list of candidate collisions suffices. Soundness uses only
the membership test below. Coverage is checked by kernel reduction. -/
def tests : Bool → List (W × W)
  | false => [
    (⟨true,true,false,false⟩,⟨false,true,false,false⟩),
    (⟨false,false,false,true⟩,⟨false,false,true,true⟩),
    (⟨true,true,false,false⟩,⟨true,false,false,false⟩),
    (⟨true,false,false,true⟩,⟨true,false,false,false⟩),
    (⟨true,true,true,false⟩,⟨true,true,true,true⟩),
    (⟨true,false,false,true⟩,⟨false,true,false,true⟩),
    (⟨true,true,false,false⟩,⟨true,false,true,false⟩),
    (⟨true,false,false,true⟩,⟨false,false,false,false⟩),
    (⟨false,false,false,true⟩,⟨false,true,false,false⟩),
    (⟨true,true,false,false⟩,⟨false,true,true,false⟩),
    (⟨true,true,true,false⟩,⟨false,false,true,true⟩),
    (⟨false,false,false,true⟩,⟨false,false,true,false⟩),
    (⟨true,true,false,false⟩,⟨false,true,true,true⟩),
    (⟨true,true,false,false⟩,⟨true,false,true,true⟩),
    (⟨true,false,false,true⟩,⟨false,false,true,true⟩),
    (⟨true,true,false,false⟩,⟨false,false,true,false⟩),
    (⟨false,false,false,true⟩,⟨false,true,true,true⟩),
    (⟨true,false,false,true⟩,⟨true,false,true,true⟩),
    (⟨false,false,false,true⟩,⟨false,true,false,true⟩),
    (⟨true,true,true,false⟩,⟨false,true,true,false⟩),
    (⟨true,true,false,false⟩,⟨false,true,false,true⟩),
    (⟨true,true,false,false⟩,⟨false,false,false,false⟩),
    (⟨true,true,true,false⟩,⟨true,false,true,false⟩),
    (⟨false,false,false,true⟩,⟨false,false,false,false⟩),
    (⟨false,false,false,true⟩,⟨true,true,false,true⟩),
    (⟨true,true,false,false⟩,⟨true,true,false,true⟩)]
  | true => [
    (⟨false,false,false,false⟩,⟨false,true,false,false⟩),
    (⟨true,true,false,false⟩,⟨true,true,false,true⟩),
    (⟨false,false,false,false⟩,⟨false,false,true,false⟩),
    (⟨true,true,true,false⟩,⟨false,true,true,false⟩),
    (⟨true,true,true,true⟩,⟨true,false,true,true⟩),
    (⟨true,true,true,true⟩,⟨true,true,false,true⟩),
    (⟨true,true,true,true⟩,⟨false,true,true,false⟩),
    (⟨false,false,false,false⟩,⟨false,true,true,false⟩),
    (⟨true,true,true,false⟩,⟨false,false,true,false⟩),
    (⟨false,false,false,false⟩,⟨true,false,true,false⟩),
    (⟨false,false,false,false⟩,⟨false,true,false,true⟩),
    (⟨false,false,false,true⟩,⟨false,false,true,false⟩),
    (⟨false,false,false,false⟩,⟨true,true,false,true⟩),
    (⟨true,true,true,false⟩,⟨false,true,false,true⟩),
    (⟨false,false,false,true⟩,⟨false,true,true,false⟩),
    (⟨true,true,false,false⟩,⟨false,false,true,false⟩),
    (⟨false,false,false,false⟩,⟨true,false,false,false⟩),
    (⟨true,true,true,false⟩,⟨true,false,true,true⟩),
    (⟨false,false,false,false⟩,⟨true,false,true,true⟩),
    (⟨true,true,true,false⟩,⟨true,true,false,true⟩),
    (⟨true,true,false,false⟩,⟨false,true,false,true⟩),
    (⟨true,true,true,true⟩,⟨false,true,true,true⟩),
    (⟨true,false,false,true⟩,⟨true,false,false,false⟩)]

def hit (flag : Bool) (F : W → W) := (tests flag).any fun p => same (F p.1) (F p.2)

def Hit (flag : Bool) (F : W → W) :=
  ∃ t, positive flag t ∧ ∃ u, ¬positive flag u ∧ F t = F u

private theorem legal {flag : Bool} {p : W × W} (hp : p ∈ tests flag) :
    positive flag p.1 ∧ ¬positive flag p.2 := by
  cases flag
  · simp only [tests,List.mem_cons,List.not_mem_nil] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h <;> simp [positive] at *
  · simp only [tests,List.mem_cons,List.not_mem_nil] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h <;> simp [positive] at *

theorem hit_spec {flag : Bool} {F : W → W} (h : hit flag F = true) : Hit flag F := by
  obtain ⟨p,hp,he⟩ := List.any_eq_true.mp h
  obtain ⟨ht,hu⟩ := legal hp
  exact ⟨p.1,ht,p.2,hu,same_spec he⟩

def three (flag : Bool) (F : W → W) (r : C) :=
  hit flag F || allC fun i => decide (i = r) || allC fun j =>
    decide (j = r ∨ j = i) || allO fun f => hit flag (clear (next F i j f) j)

def two (flag : Bool) (F : W → W) :=
  hit flag F || allC fun i => allC fun j =>
    decide (i = j) || allO fun f => three flag (clear (next F i j f) j) j

def one (flag : Bool) :=
  allC fun i => allC fun j => decide (i = j) || allO fun f => two flag (next id i j f)

/- Split by the ordered pin pair of the first gate. Each case
is an independent kernel check so the finite calculation has a
smaller peak memory requirement. -/
section
set_option Elab.async false
set_option maxHeartbeats 10000000

private def onPair (flag : Bool) (i j : C) :=
  decide (i = j) || allO fun f => two flag (next id i j f)

private theorem allC_intro (p : C → Bool) (ha : p a = true) (hb : p b = true)
    (hc : p c = true) (hd : p d = true) : allC p = true := by
  rw [allC,ha,hb,hc,hd]; rfl

private theorem pair_false_aa : onPair false a a = true := by decide +kernel
private theorem pair_false_ab : onPair false a b = true := by decide +kernel
private theorem pair_false_ac : onPair false a c = true := by decide +kernel
private theorem pair_false_ad : onPair false a d = true := by decide +kernel
private theorem pair_false_ba : onPair false b a = true := by decide +kernel
private theorem pair_false_bb : onPair false b b = true := by decide +kernel
private theorem pair_false_bc : onPair false b c = true := by decide +kernel
private theorem pair_false_bd : onPair false b d = true := by decide +kernel
private theorem pair_false_ca : onPair false c a = true := by decide +kernel
private theorem pair_false_cb : onPair false c b = true := by decide +kernel
private theorem pair_false_cc : onPair false c c = true := by decide +kernel
private theorem pair_false_cd : onPair false c d = true := by decide +kernel
private theorem pair_false_da : onPair false d a = true := by decide +kernel
private theorem pair_false_db : onPair false d b = true := by decide +kernel
private theorem pair_false_dc : onPair false d c = true := by decide +kernel
private theorem pair_false_dd : onPair false d d = true := by decide +kernel
private theorem pair_true_aa : onPair true a a = true := by decide +kernel
private theorem pair_true_ab : onPair true a b = true := by decide +kernel
private theorem pair_true_ac : onPair true a c = true := by decide +kernel
private theorem pair_true_ad : onPair true a d = true := by decide +kernel
private theorem pair_true_ba : onPair true b a = true := by decide +kernel
private theorem pair_true_bb : onPair true b b = true := by decide +kernel
private theorem pair_true_bc : onPair true b c = true := by decide +kernel
private theorem pair_true_bd : onPair true b d = true := by decide +kernel
private theorem pair_true_ca : onPair true c a = true := by decide +kernel
private theorem pair_true_cb : onPair true c b = true := by decide +kernel
private theorem pair_true_cc : onPair true c c = true := by decide +kernel
private theorem pair_true_cd : onPair true c d = true := by decide +kernel
private theorem pair_true_da : onPair true d a = true := by decide +kernel
private theorem pair_true_db : onPair true d b = true := by decide +kernel
private theorem pair_true_dc : onPair true d c = true := by decide +kernel
private theorem pair_true_dd : onPair true d d = true := by decide +kernel

theorem checked (flag : Bool) : one flag = true := by
  change allC (fun i => allC (onPair flag i)) = true
  cases flag
  · apply allC_intro
    · exact allC_intro (onPair false a) pair_false_aa pair_false_ab pair_false_ac pair_false_ad
    · exact allC_intro (onPair false b) pair_false_ba pair_false_bb pair_false_bc pair_false_bd
    · exact allC_intro (onPair false c) pair_false_ca pair_false_cb pair_false_cc pair_false_cd
    · exact allC_intro (onPair false d) pair_false_da pair_false_db pair_false_dc pair_false_dd
  · apply allC_intro
    · exact allC_intro (onPair true a) pair_true_aa pair_true_ab pair_true_ac pair_true_ad
    · exact allC_intro (onPair true b) pair_true_ba pair_true_bb pair_true_bc pair_true_bd
    · exact allC_intro (onPair true c) pair_true_ca pair_true_cb pair_true_cc pair_true_cd
    · exact allC_intro (onPair true d) pair_true_da pair_true_db pair_true_dc pair_true_dd

end

theorem advance {flag : Bool} {F : W → W} (h : Hit flag F) (i j : C) (f : Op) :
    Hit flag (clear (next F i j f) j) := by
  obtain ⟨t,ht,u,hu,he⟩ := h
  exact ⟨t,ht,u,hu,by simp only [clear,next,he]⟩

theorem canonical (flag : Bool) (i j : C) (hij : i ≠ j) (f : Op) (l r : C) (hlr : l ≠ r) (h : Op)
    (p q : C) (hpr : p ≠ r) (hqr : q ≠ r) (hpq : p ≠ q) (k : Op) :
    let F := next (next id i j f) l r h
    ∃ t, positive flag t ∧ ∃ u, ¬positive flag u ∧
      (∀ v, v ≠ r → v ≠ p → v ≠ q → get (F t) v = get (F u) v) ∧
      k (get (F t) p) (get (F t) q) = k (get (F u) p) (get (F u) q) := by
  let G := next id i j f
  let L := clear (next G l r h) r
  have ok : two flag G = true := by
    have h0 := allC_spec (allC_spec (checked flag) i) j
    change (decide (i = j) || allO _) = true at h0
    simp only [hij,decide_false,Bool.false_or] at h0
    exact allO_spec h0 f
  have hh : Hit flag (clear (next L p q k) q) := by
    unfold two at ok
    rcases Bool.or_eq_true_iff.mp ok with ht|ht
    · exact advance (advance (hit_spec ht) l r h) p q k
    have he := allC_spec (allC_spec ht l) r
    simp only [hlr,decide_false,Bool.false_or] at he
    have he' : three flag L r = true := allO_spec he h
    unfold three at he'
    rcases Bool.or_eq_true_iff.mp he' with ht|ht
    · exact advance (hit_spec ht) p q k
    have hp := allC_spec ht p
    simp only [hpr,decide_false,Bool.false_or] at hp
    have hq := allC_spec hp q
    simp only [hqr,hpq.symm,or_self,decide_false,Bool.false_or] at hq
    exact hit_spec (allO_spec hq k)
  obtain ⟨t,ht,u,hu,he⟩ := hh
  refine ⟨t,ht,u,hu,?_,?_⟩
  · intro v hvr hvp hvq
    have e := congrArg (fun z => get z v) he
    simpa only [clear,next,get_set,if_neg hvq,if_neg hvp,L,G,if_neg hvr] using e
  · have e := congrArg (fun z => get z p) he
    simpa only [clear,next,get_set,if_neg hpq,if_pos,L,G,if_neg hpr,if_neg hqr] using e

theorem third_general (b : Bool) (A : Finset (Fin n)) (x : Address n) (S : Finset (Address n))
    (e : C → Fin n) (he : Function.Injective e) (ha : ∀ i ∈ A, ∃ v, e v = i)
    (word : W → Address n) (hw : ∀ t, reflects x e (word t) t)
    (hc : ∀ t, cube A x (word t)) (hs : ∀ t, word t ∈ S ↔ positive b t) :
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
  obtain ⟨t,ht,u,hu,hv,hk⟩ := canonical b i j (ne hij) f' l r (ne hlr) h'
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

end FourCheck520
#print axioms FourCheck520.checked
#print axioms FourCheck520.third_general
