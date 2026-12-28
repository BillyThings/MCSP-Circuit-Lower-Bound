import MCSP613.Bound
/-! A control. Constant first-coordinate derivative holds on every
affine table and detects each isolated change, yet admits NO tables. -/
namespace Derivative523
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {m : ℕ}

def pos (b : Bool) (y : Address m) : Address (m+1) := Fin.cons b y

def accepts (t : Table (m+1)) : Prop :=
  ∃ b, ∀ y : Address m, t (pos true y) = xor (t (pos false y)) b

theorem signs (a b : Bool) : signBit a = signBit b → a = b := by
  cases a <;> cases b <;> norm_num [signBit]

theorem affine (s : Sample (m+1)) : accepts (probe s) := by
  refine ⟨s.1 0,fun y => signs _ _ ?_⟩
  rw [sign_xor,probe_sign,probe_sign,Fin.prod_univ_succ,Fin.prod_univ_succ]
  cases he : s.1 0 <;> cases hb : s.2 <;> simp [pos,signBit,he,hb]

def change (t : Table (m+1)) (b : Bool) (x : Address m) : Table (m+1) :=
  fun i => if i = pos b x then !(t i) else t i

theorem pos_eq (b c : Bool) (x y : Address m) :
    pos b x = pos c y ↔ b = c ∧ x = y := by
  constructor
  · intro h
    exact ⟨by simpa [pos] using congrFun h 0,funext fun i => by
      simpa [pos] using congrFun h i.succ⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem single (hm : 0 < m) (t : Table (m+1)) (ht : accepts t)
    (b : Bool) (x : Address m) : ¬accepts (change t b x) := by
  obtain ⟨k,hk⟩ := ht
  rintro ⟨v,hv⟩
  let y : Address m := fun i => !(x i)
  have ne : y ≠ x := fun h => by
    have bad := congrFun h ⟨0,hm⟩
    simp [y] at bad
  have e := hv y
  simp [change,pos_eq,ne,hk] at e
  have h : k = v := e
  subst v
  have g := hv x
  cases b <;> simp [change,pos_eq,hk] at g

def extend (p : Table m × Bool) : Table (m+1) :=
  fun x => xor (p.1 (fun i => x i.succ)) (p.2 && x 0)

theorem at_pos (p : Table m × Bool) (b : Bool) (y : Address m) :
    extend p (pos b y) = xor (p.1 y) (p.2 && b) := by simp [extend,pos]

theorem inj : Function.Injective (extend (m := m)) := by
  rintro ⟨u,b⟩ ⟨v,c⟩ h
  have eq : u = v := funext fun y => by
    simpa [at_pos] using congrFun h (pos false y)
  subst v
  have hb := congrFun h (pos true (fun _ => false))
  cases b <;> cases c <;> simp [at_pos] at hb ⊢

theorem image_exact : univ.filter (@accepts m) = univ.image extend := by
  ext t
  simp only [mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨(fun y => t (pos false y), b),?_⟩
    funext x
    obtain ⟨z,y,rfl⟩ : ∃ z y, x = pos z y := by
      refine ⟨x 0,fun i => x i.succ,?_⟩
      funext i
      cases i using Fin.cases <;> simp [pos]
    cases z <;> simp [at_pos,hb]
  · rintro ⟨p,rfl⟩
    exact ⟨p.2,fun y => by simp [at_pos]⟩

theorem count : (univ.filter (@accepts m)).card = 2^(2^m+1) := by
  rw [image_exact,card_image_of_injective _ inj,card_univ,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_bool,address_card,size,pow_succ]

theorem false_positive (hn : 112 ≤ m+1) :
    ∃ t : Table (m+1), accepts t ∧ ¬Yes (m+1) t := by
  by_contra! all
  have sub : univ.filter (@accepts m) ⊆ univ.filter (Yes (m+1)) :=
    fun t h => mem_filter.mpr ⟨mem_univ _,all t (mem_filter.mp h).2⟩
  have le := (card_le_card sub).trans (yes_bound _)
  rw [count] at le
  have large := exponential_margin (by omega : 32 ≤ m+1)
  rw [size,pow_succ 2 m] at large
  have small := desc_bound (by omega : 2 ≤ m+1)
  have lt : desc (m+1) < 2^m+1 := by omega
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) lt)) le

end
end Derivative523
#check Derivative523.count
#print axioms Derivative523.false_positive
