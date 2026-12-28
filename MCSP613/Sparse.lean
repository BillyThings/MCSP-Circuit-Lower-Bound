import MCSP613.Signals

/-! §5. A sparse, nonempty set of YES tables requires many
non-parity gates. Freeze the left pin at each such gate on a YES
input. The frozen circuit is affine. Equal frozen records can be
translated into the YES fibre, providing a counting injection. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ}

def combine (a b c : Bool) := xor (xor a b) c
def triple {α : Type} (a b c : α → Bool) := fun i => combine (a i) (b i) (c i)

theorem combine_eq (a c : Bool) : combine a a c = c := by
  cases a <;> cases c <;> decide

theorem triple_cancel {α : Type} (x y t : α → Bool) : triple (triple x y t) y t = x := by
  funext i
  simp only [triple,combine]
  cases x i <;> cases y i <;> cases t i <;> decide

theorem wire_affine {α : Type} (w : Wire α g) (x y t : α → Bool) (a b c : Fin g → Bool) :
    read (triple x y t) (triple a b c) w = combine (read x a w) (read y b w) (read t c w) := by
  rcases w with _ | (_ | ⟨⟩) <;> rfl

def affineOp (op : Op) :=
  ∀ a b c x y z, op (combine a b c) (combine x y z) = combine (op a x) (op b y) (op c z)

private theorem unary_affine (f : Bool → Bool) (a b c : Bool) :
    f (combine a b c) = combine (f a) (f b) (f c) := by
  cases a <;> cases b <;> cases c <;> simp only [combine] <;>
    simp <;> cases f false <;> cases f true <;> rfl

private theorem parity_affine (op : Op) (h : parityGate op) : affineOp op := by
  obtain ⟨t,ht⟩ := h
  intro a b c x y z
  simp only [ht,combine]
  clear ht
  revert a b c x y z t
  decide

def freeze (c : Decision n g) (t : Table n) : Decision n g :=
  (fun i => ((c.1 i).1,(c.1 i).2.1, if parityGate (c.1 i).2.2 then (c.1 i).2.2
    else fun _ b => (c.1 i).2.2 (read t (run c t g) (c.1 i).1) b), c.2)

theorem freeze_ordered {c : Decision n g} (h : Ordered c) (t : Table n) :
    Ordered (freeze c t) := h

theorem freeze_affine (c : Decision n g) (t : Table n) (i : Fin g) :
    affineOp ((freeze c t).1 i).2.2 := by
  simp only [freeze]
  split
  · exact parity_affine _ (by assumption)
  · intro a b d x y z
    exact unary_affine ((c.1 i).2.2 (read t (run c t g) (c.1 i).1)) x y z

theorem run_affine {c : Decision n g} (h : ∀ i, affineOp (c.1 i).2.2)
    (x y t : Table n) (k : ℕ) :
    run c (triple x y t) k = triple (run c x k) (run c y k) (run c t k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    simp only [run, ih, wire_affine]
    exact h i _ _ _ _ _ _

theorem eval_affine {c : Decision n g} (h : ∀ i, affineOp (c.1 i).2.2)
    (x y t : Table n) :
    eval c (triple x y t) = combine (eval c x) (eval c y) (eval c t) := by
  simp only [eval, run_affine h, wire_affine]
  exact unary_affine (fun a => xor a c.2.2) _ _ _

/-- A consistent assignment on an ordered network is its evaluation. -/
theorem fixed_run {α : Type} {c : Net α g} (h : Ordered c) (x : α → Bool)
    (f : Fin g → Bool) (eq : ∀ i, f i = (c.1 i).2.2 (read x f (c.1 i).1)
      (read x f (c.1 i).2.1)) : run c x g = f := by
  have aux (k) (i : Fin g) (hi : i.val < k) : run c x k i = f i := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      have rd (w : Wire α g) (hw : available i.val w) : read x (run c x k) w = read x f w := by
        rcases w with _ | (j | _)
        · rfl
        · exact ih j (by change j.val < i.val at hw; omega)
        · rfl
      rw [run,eq i]
      dsimp only
      rw [rd _ (h i).1, rd _ (h i).2]
  exact funext (fun i => aux g i i.isLt)

theorem frozen_pivot {c : Decision n g} (hc : Ordered c) (t : Table n) :
    run (freeze c t) t g = run c t g := by
  apply fixed_run (freeze_ordered hc t)
  intro i
  conv_lhs => rw [gate_eval hc]
  simp only [freeze]
  split <;> rfl

abbrev Record (c : Decision n g) := (↥(corners c) → Bool) × Bool
def record (c : Decision n g) (t x : Table n) : Record c :=
  (fun i => read x (run (freeze c t) x g) (c.1 i).1, eval (freeze c t) x)

theorem same_record {c : Decision n g} (hc : Ordered c) {t x : Table n}
    (h : record c t x = record c t t) : eval c x = eval c t := by
  have first := congrArg Prod.fst h
  have second := congrArg Prod.snd h
  change eval (freeze c t) x = eval (freeze c t) t at second
  have hr : run c x g = run (freeze c t) x g := by
    apply fixed_run hc
    intro i
    conv_lhs => rw [gate_eval (freeze_ordered hc t)]
    simp only [freeze]
    split
    · rfl
    · next hnot =>
      have mem : i ∈ corners c := by simp [corners,allXor,hnot]
      have hx := congrFun first ⟨i,mem⟩
      change read x (run (freeze c t) x g) (c.1 i).1 =
        read t (run (freeze c t) t g) (c.1 i).1 at hx
      rw [frozen_pivot hc] at hx
      exact congrArg (fun b => (c.1 i).2.2 b _) hx.symm
  change xor (read x (run (freeze c t) x g) c.2.1) c.2.2 =
    xor (read t (run (freeze c t) t g) c.2.1) c.2.2 at second
  rw [← hr, frozen_pivot hc] at second
  exact second

theorem record_translate (c : Decision n g) {x y : Table n} (t : Table n)
    (h : record c t x = record c t y) :
    record c t (triple x y t) = record c t t := by
  apply Prod.ext
  · funext i
    have hh := congrFun (congrArg Prod.fst h) i
    simp only [record] at hh ⊢
    rw [run_affine (freeze_affine c t),wire_affine,hh,combine_eq]
  · have hh := congrArg Prod.snd h
    simp only [record] at hh ⊢
    rw [eval_affine (freeze_affine c t),hh,combine_eq]

open Classical in
theorem yes_card (n : ℕ) : Fintype.card {t : Table n // Yes n t} ≤ 2^desc n := by
  simpa [Fintype.card_subtype] using yes_bound n

/-- Converting a fibre-counting injection to a lower bound on bits. -/
theorem count_bits {κ : Type} [Fintype κ] {k : ℕ} (hk : Fintype.card κ = 2^k)
    (inj : Table n ↪ κ × {t : Table n // Yes n t}) :
    size n ≤ k + desc n := by
  have h := Fintype.card_le_of_injective inj inj.injective
  rw [Fintype.card_prod,hk] at h
  have h' := h.trans (Nat.mul_le_mul_left _ (yes_card n))
  rw [← pow_add] at h'
  change Fintype.card (Address n → Bool) ≤ _ at h'
  rw [Fintype.card_fun,Fintype.card_bool,address_card] at h'
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h'

/-- Unconditional §5 nonlinear gate count on the actual MCSP problem.
For a simplified network all non-parity gates are nonlinear corners. -/
theorem sparse_count {c : Decision n g} (hc : Decides n c) :
    size n ≤ L c + 1 + desc n := by
  let t := probe ((fun _ : Fin n => false),false)
  let r := record c t
  let rep := Function.invFun r
  have key (x : Table n) : r x = r (rep (r x)) := (Function.invFun_eq ⟨x,rfl⟩).symm
  have member (x : Table n) : Yes n (triple x (rep (r x)) t) := by
    apply (hc.2 _).mp
    rw [same_record hc.1 (record_translate c t (key x))]
    exact (hc.2 t).mpr (probe_yes _)
  let enc := fun x => (r x, (⟨_,member x⟩ : {y : Table n // Yes n y}))
  have inj : Function.Injective enc := by
    intro x y h
    have h1 : r x = r y := congrArg Prod.fst h
    have h2 : triple x (rep (r x)) t = triple y (rep (r y)) t :=
      congrArg (fun a => a.2.val) h
    rw [h1] at h2
    simpa only [triple_cancel] using congrArg (fun u => triple u (rep (r y)) t) h2
  refine count_bits (κ := Record c) ?_ ⟨enc,inj⟩
  simp [Record, Fintype.card_fun,L,pow_succ]

end
end MCSP613
