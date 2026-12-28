import MCSP613.Lift

/-! Two exact counts with no assumption that arbitrary port vectors are realisable. -/
namespace Lift524
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g} (d : Cut c)
variable (s : Finset (Port c)) (t : Table n)

def key (x : Table n) : ↥s → Bool := fun i => d.A x i.val
abbrev Patterns := Set.range (key d s)
abbrev Blind := {y : Table n // ∀ i ∈ s, d.A y i = false}
instance blindFinite : Fintype (Blind d s) := Fintype.ofFinite _
def visible (x : Table n) : ↥(Patterns d s) := ⟨key d s x,x,rfl⟩
def rep (p : ↥(Patterns d s)) : Table n := Classical.choose p.property
theorem rep_key (p : ↥(Patterns d s)) : key d s (rep d s p) = p.val :=
  Classical.choose_spec p.property

theorem zero : d.A (fun _ => false) = fun _ => false := by
  have h := d.additive (fun _ => false) (fun _ => false)
  funext i
  exact (congrFun h i).trans (Bool.xor_self _)

theorem cancel {α : Type} (x y : α → Bool) : addBits (addBits x y) y = x := by
  funext i
  simp [addBits,Bool.xor_assoc]

def difference (x : Table n) : Blind d s :=
  ⟨addBits x (rep d s (visible d s x)), by
    intro i hi
    have e : d.A (rep d s (visible d s x)) i = d.A x i :=
      congrFun (rep_key d s (visible d s x)) ⟨i,hi⟩
    simp [d.additive,addBits,e]⟩

def split : Table n ≃ ↥(Patterns d s) × Blind d s where
  toFun x := (visible d s x, difference d s x)
  invFun p := addBits p.2.val (rep d s p.1)
  left_inv x := cancel _ _
  right_inv := by
    rintro ⟨p,y⟩
    have e : visible d s (addBits y.val (rep d s p)) = p := by
      apply Subtype.ext
      change key d s _ = p.val
      rw [← rep_key d s p]
      funext i
      simp [key,d.additive,addBits,y.property i.val i.property]
    apply Prod.ext
    · exact e
    · apply Subtype.ext
      change addBits (addBits y.val (rep d s p))
        (rep d s (visible d s (addBits y.val (rep d s p)))) = y.val
      rw [e,cancel]

theorem partition :
    Fintype.card ↥(Patterns d s) * Fintype.card (Blind d s) = 2 ^ size n := by
  rw [← Fintype.card_prod,← Fintype.card_congr (split d s)]
  simp [Table,Fintype.card_fun,address_card,size]

def target (y : Table n) := addBits (values c t) (d.A y)
def shift (z : Bits c) := addBits (d.side (values c t)) (d.side z)

private theorem reorganize (a b e f k : Bool) :
    xor (xor a b) e = xor (xor (xor a e) k) f ↔ k = xor b f := by
  revert a b e f k
  decide

theorem correct_iff (y w : Table n) :
    values c (addBits (addBits t y) w) = target d t y ↔
    d.A w = shift d t (target d t y) := by
  rw [d.consistent,d.additive,d.additive]
  have pivot := (d.consistent t (values c t)).mp rfl
  have point (i : Port c) : target d t y i =
      addBits (addBits (addBits (d.A t) (d.A y)) (d.A w)) (d.side (target d t y)) i ↔
      d.A w i = shift d t (target d t y) i := by
    have a : target d t y i = xor (xor (d.A t i) (d.side (values c t) i)) (d.A y i) :=
      congrArg (fun u => xor u (d.A y i)) (congrFun pivot i)
    rw [a]
    exact reorganize _ _ _ _ _
  exact ⟨fun h => funext fun i => (point i).mp (congrFun h i),
    fun h => funext fun i => (point i).mpr (congrFun h i)⟩

theorem feasible (y : Table n) :
    (∃ u, values c u = target d t y) ↔ ∃ w, d.A w = shift d t (target d t y) := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨addBits (addBits t y) u, (correct_iff d t _ _).mp ?_⟩
    have h : ∀ x : Table n, addBits x (addBits x u) = u := by
      intro x
      funext i
      simp [addBits,← Bool.xor_assoc]
    rwa [h]
  · rintro ⟨w,hw⟩
    exact ⟨_,(correct_iff d t y w).mpr hw⟩

def Covers : Prop := ∀ y : Blind d s, ∃ w, d.A w = shift d t (target d t y.val)
abbrev Actual := {u : Table n // ∃ y : Blind d s, values c u = target d t y.val}
instance actualFinite : Fintype (Actual d s t) := Fintype.ofFinite _

def correction (z : Bits c) : Table n :=
  if h : ∃ w, d.A w = shift d t z then Classical.choose h else fun _ => false

theorem realizes (h : Covers d s t) (y : Blind d s) :
    values c (addBits (addBits t y.val) (correction d t (target d t y.val))) =
      target d t y.val := by
  rw [correct_iff, correction, dif_pos (h y)]
  exact Classical.choose_spec (h y)

def forward (h : Covers d s t) (y : Blind d s) : Actual d s t :=
  ⟨_, y, realizes d s t h y⟩

def back (u : Actual d s t) : Table n :=
  addBits t (addBits u.val (correction d t (values c u.val)))

private theorem left (h : Covers d s t) (y : Blind d s) :
    back d s t (forward d s t h y) = y.val := by
  unfold back
  rw [show values c (forward d s t h y).val = _ from realizes d s t h y]
  change addBits t (addBits (addBits (addBits t y.val) _) _) = y.val
  rw [cancel]
  funext i
  simp [addBits,← Bool.xor_assoc]

theorem same_fibre (x u : Table n) :
    values c x = values c u ↔ d.A x = d.A u := by
  have k := (d.consistent u (values c u)).mp rfl
  rw [d.consistent]
  constructor
  · intro h
    funext i
    have l := congrFun (h.symm.trans k) i
    simpa [addBits] using l
  · intro h
    rwa [h]

theorem back_target (h : Covers d s t) (u : Actual d s t) :
    values c u.val = target d t (back d s t u) := by
  obtain ⟨y,hy⟩ := u.property
  let v := forward d s t h y
  have hv : values c v.val = target d t y.val := realizes d s t h y
  have same := (same_fibre d u.val v.val).mp (hy.trans hv.symm)
  have e : d.A (back d s t u) = d.A (back d s t v) := by
    unfold back
    simp only [d.additive,same,hy,hv]
  rw [target,e,show back d s t v = y.val from left d s t h y]
  exact hy

theorem back_blind (h : Covers d s t) (u : Actual d s t) (i : Port c) (hi : i ∈ s) :
    d.A (back d s t u) i = false := by
  obtain ⟨y,hy⟩ := u.property
  have e := congrFun ((back_target d s t h u).symm.trans hy) i
  have k : d.A (back d s t u) i = d.A y.val i := by simpa [target,addBits] using e
  exact k.trans (y.property i hi)

def bijection (h : Covers d s t) : Blind d s ≃ Actual d s t where
  toFun := forward d s t h
  invFun u := ⟨back d s t u,back_blind d s t h u⟩
  left_inv y := Subtype.ext (left d s t h y)
  right_inv u := by
    apply Subtype.ext
    change addBits (addBits t (back d s t u))
      (correction d t (target d t (back d s t u))) = u.val
    rw [← back_target d s t h u,back]
    have e : ∀ x : Table n, addBits t (addBits t x) = x := by
      intro x
      funext i
      simp [addBits,← Bool.xor_assoc]
    rw [e,cancel]

theorem exact_count (h : Covers d s t) :
    Fintype.card ↥(Patterns d s) * Fintype.card (Actual d s t) = 2 ^ size n := by
  rw [← Fintype.card_congr (bijection d s t h),partition]

theorem forced (hf : Forces d t s) (y : Blind d s) :
    agrees d.marks (d.side (values c t)) (d.side (target d t y.val)) ∧
    ∀ u, values c u = target d t y.val → eval c u = true := by
  apply hf
  intro i hi
  simp [target,addBits,y.property i hi]

theorem covered (hf : Forces d t s) : Covers d s t :=
  fun y => d.repair _ _ (forced d s t hf y).1

theorem actual_yes (hc : Decides n c) (hf : Forces d t s) (u : Actual d s t) :
    Yes n u.val := by
  obtain ⟨y,hy⟩ := u.property
  exact (hc.2 _).mp ((forced d s t hf y).2 _ hy)

theorem patterns_lower {α : Type} [Fintype α] (f : α → Table n)
    (hinj : Function.Injective f) (hyes : ∀ x, Yes n (f x))
    (h : Fintype.card ↥(Patterns d s) * Fintype.card α = 2 ^ size n) :
    2 ^ size n ≤ Fintype.card ↥(Patterns d s) * 2 ^ desc n := by
  rw [← h]
  apply Nat.mul_le_mul_left
  let e : α → {x : Table n // Yes n x} := fun a => ⟨f a,hyes a⟩
  have he : Function.Injective e := fun _ _ eq => hinj (congrArg Subtype.val eq)
  refine (Fintype.card_le_of_injective e he).trans ?_
  simpa [Fintype.card_subtype] using yes_bound n

theorem bits (h : 2 ^ size n ≤ Fintype.card ↥(Patterns d s) * 2 ^ desc n) :
    size n ≤ s.card + desc n := by
  have le : Fintype.card ↥(Patterns d s) ≤ 2 ^ s.card := by
    have h' := Fintype.card_le_of_injective
      (fun p : ↥(Patterns d s) => p.val) Subtype.val_injective
    simpa [Fintype.card_fun] using h'
  have k := h.trans (Nat.mul_le_mul_right _ le)
  rw [← pow_add] at k
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp k

theorem reached_patterns (hc : Decides n c) (hf : Forces d t s) :
    2 ^ size n ≤ Fintype.card ↥(Patterns d s) * 2 ^ desc n :=
  patterns_lower d s Subtype.val Subtype.val_injective (actual_yes d s t hc hf)
    (exact_count d s t (covered d s t hf))

theorem reached_count (hc : Decides n c) (hf : Forces d t s) :
    size n ≤ s.card + desc n := bits d s (reached_patterns d s t hc hf)

theorem rank_patterns (hc : Decides n c) :
    2 ^ size n ≤ Fintype.card ↥(Patterns d d.rows) * 2 ^ desc n := by
  let p := ((fun _ : Fin n => false),false)
  let f := fun y : Blind d d.rows => addBits (probe p) y.val
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    have e := congrFun h i
    simpa [f,addBits] using e
  apply patterns_lower d d.rows f inj _ (partition d d.rows)
  intro y
  have a : d.A y.val = d.A (fun _ => false) := by
    apply d.spans
    rw [zero]
    exact y.property
  have eq : values c (f y) = values c (probe p) := by
    apply (same_fibre d _ _).mpr
    unfold f
    rw [d.additive,a,zero]
    funext i
    simp [addBits]
  exact (hc.2 _).mp ((d.verdict _ _ eq).trans ((hc.2 _).mpr (probe_yes _)))

theorem rank_count (hc : Decides n c) : size n ≤ d.rows.card + desc n :=
  bits d d.rows (rank_patterns d hc)

end
end Lift524
#check Lift524.exact_count
#check Lift524.same_fibre
#check Lift524.feasible
#print axioms Lift524.reached_count
#print axioms Lift524.rank_count
