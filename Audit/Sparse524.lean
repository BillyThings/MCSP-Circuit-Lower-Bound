import MCSP613.Sparse

/-! Count the real input tables fixing a set of source wires. A single
wire may cover arbitrarily many non-affine gates on either pin. The
affine image in the product formula consists only of attained words. -/
namespace Sparse524
noncomputable section
open MCSP613 Finset
open scoped Classical

variable {n g : ℕ} {c : Decision n g}
abbrev Wires (n g : ℕ) := Finset (Wire (Address n) g)
variable {s : Wires n g}

/-- For a fixed truth table, read every source in the set. -/
def observe (c : Decision n g) (s : Wires n g) (x : Table n) : ↥s → Bool :=
  fun w => read x (run c x g) w.val

def Covers (c : Decision n g) (s : Wires n g) :=
  ∀ i, ¬affineOp (c.1 i).2.2 → (c.1 i).1 ∈ s ∨ (c.1 i).2.1 ∈ s

/-- Freeze only one argument of each non-affine operation. -/
def linearize (c : Decision n g) (s : Wires n g) (t : Table n) : Decision n g :=
  (fun i =>
    let a := (c.1 i).1
    let b := (c.1 i).2.1
    let f := (c.1 i).2.2
    (a,b,if affineOp f then f
      else if a ∈ s then fun _ v => f (read t (run c t g) a) v
      else fun u _ => f u (read t (run c t g) b)), c.2)

theorem ordered (hc : Ordered c) (s : Wires n g) (t : Table n) :
    Ordered (linearize c s t) := hc

theorem unary (f : Bool → Bool) (a b d : Bool) :
    f (combine a b d) = combine (f a) (f b) (f d) := by
  cases a <;> cases b <;> cases d <;> simp only [combine] <;>
    simp <;> cases f false <;> cases f true <;> rfl

theorem affine (c : Decision n g) (s : Wires n g) (t : Table n) (i : Fin g) :
    affineOp ((linearize c s t).1 i).2.2 := by
  simp only [linearize]
  split
  · assumption
  · split
    · intro a b d x y z
      exact unary _ x y z
    · intro a b d x y z
      exact unary (fun u => (c.1 i).2.2 u _) a b d

/-- If the selected inputs have their pivot values in a proposed run,
the original and modified operations agree at every gate. -/
theorem op_eq (hs : Covers c s) (t x : Table n) (v : Fin g → Bool)
    (hm : ∀ w ∈ s, read x v w = read t (run c t g) w) (i : Fin g) :
    ((linearize c s t).1 i).2.2 (read x v (c.1 i).1) (read x v (c.1 i).2.1) =
      (c.1 i).2.2 (read x v (c.1 i).1) (read x v (c.1 i).2.1) := by
  simp only [linearize]
  split
  · rfl
  · next h =>
    split
    · next h₁ => rw [hm _ h₁]
    · next h₁ => rw [hm _ ((hs i h).resolve_left h₁)]

/-- The pivot fibre of the modified network is exactly the original
pivot fibre. Neither network need agree away from it. -/
theorem fibre_iff (hc : Ordered c) (hs : Covers c s) (t x : Table n) :
    observe (linearize c s t) s x = observe c s t ↔ observe c s x = observe c s t := by
  constructor
  · intro h
    have eq : run c x g = run (linearize c s t) x g := by
      apply fixed_run hc
      intro i
      conv_lhs => rw [gate_eval (ordered hc s t)]
      exact op_eq hs t x _ (fun w hw => congrFun h ⟨w,hw⟩) i
    unfold observe at h ⊢
    rwa [eq]
  · intro h
    have eq : run (linearize c s t) x g = run c x g := by
      apply fixed_run (ordered hc s t)
      intro i
      conv_lhs => rw [gate_eval hc]
      exact (op_eq hs t x _ (fun w hw => congrFun h ⟨w,hw⟩) i).symm
    unfold observe at h ⊢
    rwa [eq]

/-- Each attained affine record has the same number of preimages.
Translation by x XOR t exchanges the two fibres. -/
theorem equal_fibres {α : Type} [DecidableEq (α → Bool)] (f : Table n → α → Bool)
    (aff : ∀ x y z, f (triple x y z) = triple (f x) (f y) (f z)) (x t : Table n) :
    (univ.filter fun y => f y = f x).card = (univ.filter fun y => f y = f t).card := by
  refine card_nbij' (fun y => triple y x t) (fun y => triple y x t) ?_ ?_
    (fun y _ => triple_cancel y x t) (fun y _ => triple_cancel y x t)
  · intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [aff,(mem_filter.mp hy).2]
    funext i
    exact combine_eq _ _
  · intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [aff,(mem_filter.mp hy).2]
    funext i
    change combine (f t i) (f x i) (f t i) = f x i
    cases f t i <;> cases f x i <;> rfl

def fibre (c : Decision n g) (s : Wires n g) (t : Table n) :=
  univ.filter (fun x => observe c s x = observe c s t)

def attained (c : Decision n g) (s : Wires n g) (t : Table n) :=
  univ.image (observe (linearize c s t) s)

theorem product (hc : Ordered c) (hs : Covers c s) (t : Table n) :
    2 ^ size n = (attained c s t).card * (fibre c s t).card := by
  let f := observe (linearize c s t) s
  have aff (x y z : Table n) : f (triple x y z) = triple (f x) (f y) (f z) := by
    funext i
    simp only [f,observe,run_affine (affine c s t),wire_affine,triple]
  have key : f t = observe c s t := (fibre_iff hc hs t t).mpr rfl
  have same : univ.filter (fun y => f y = f t) = fibre c s t := by
    ext y
    simp only [fibre,mem_filter,mem_univ,true_and,key]
    exact fibre_iff hc hs t y
  have all : Set.MapsTo f (↑(univ : Finset (Table n))) ↑(attained c s t) :=
    fun x hx => mem_image_of_mem f hx
  calc
    2 ^ size n = (univ : Finset (Table n)).card := by
      rw [card_univ,Fintype.card_fun,Fintype.card_bool,address_card]
    _ = _ := card_eq_sum_card_fiberwise all
    _ = _ := by
      apply sum_const_nat
      intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact (equal_fibres f aff x t).trans (congrArg Finset.card same)

theorem real_yes (hc : Decides n c) (ho : c.2.1 ∈ s) {t : Table n} (ht : Yes n t) :
    fibre c s t ⊆ univ.filter (Yes n) := by
  intro x hx
  have eq := congrFun (mem_filter.mp hx).2 ⟨c.2.1,ho⟩
  refine mem_filter.mpr ⟨mem_univ _,(hc.2 x).mp ?_⟩
  exact (congrArg (fun b => xor b c.2.2) eq).trans ((hc.2 t).mpr ht)

theorem sparse_cover (hc : Decides n c) (hs : Covers c s) (ho : c.2.1 ∈ s) :
    size n ≤ s.card + desc n := by
  let t := probe ((fun _ : Fin n => false),false)
  have hi : (attained c s t).card ≤ 2 ^ s.card := by
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] using
      card_le_univ (attained c s t)
  have hf := (card_le_card (real_yes hc ho (show Yes n t from probe_yes _))).trans (yes_bound n)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [product hc.1 hs t, pow_add]
  exact Nat.mul_le_mul hi hf

theorem parity (f : Op) (h : parityGate f) : affineOp f := by
  obtain ⟨b,hb⟩ := h
  intro u v w x y z
  simp only [hb,combine]
  clear hb
  revert u v w x y z b
  decide

def left (c : Decision n g) := (corners c).image fun i => (c.1 i).1

theorem left_count (hc : Decides n c) : size n ≤ (left c).card + 1 + desc n := by
  have h : Covers c (insert c.2.1 (left c)) := by
    intro i hi
    have hn : i ∈ corners c := by
      simp only [corners,mem_sdiff,mem_univ,allXor,mem_filter,true_and]
      exact fun hp => hi (parity _ hp)
    exact Or.inl (mem_insert_of_mem (mem_image_of_mem _ hn))
  exact (sparse_cover hc h (mem_insert_self _ _)).trans
    (Nat.add_le_add_right (card_insert_le _ _) _)

theorem sparse_count (hc : Decides n c) : size n ≤ L c + 1 + desc n :=
  (left_count hc).trans (Nat.add_le_add_right (Nat.add_le_add_right card_image_le 1) _)

end
end Sparse524
#check Sparse524.product
#check Sparse524.sparse_cover
#check Sparse524.sparse_count
#print axioms Sparse524.sparse_count
