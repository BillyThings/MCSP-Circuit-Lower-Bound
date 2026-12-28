import Final526

/-! An inner convention with no constant input and an unsigned output.
A constant or a standalone negated variable can cost one gate here.
At every positive budget the small-function tests coincide. -/
namespace Plain526
noncomputable section
open MCSP613 Exact526 Pad526
variable {α : Type} {n g s : ℕ}

def legal : Wire α g → Prop
  | .inr (.inr _) => False
  | _ => True

def Plain (c : Net α g) := c.2.2 = false ∧ legal c.2.1 ∧
    ∀ i, legal (c.1 i).1 ∧ legal (c.1 i).2.1

def Test (n s : ℕ) (t : Table n) : Prop :=
  ∃ k ≤ s, ∃ c : Net (Fin n) k, Ordered c ∧ Plain c ∧ eval c = t

def reroute (a : α) : Wire α g → Wire α g
  | .inr (.inr _) => .inl a
  | w => w

def decode (b : Fin g → Bool) : Wire α g → Bool → Bool
  | .inl _ => id
  | .inr (.inl j) => fun v => xor v (b j)
  | .inr (.inr _) => fun _ => false

theorem pin (a : α) (w : Wire α g) (t : ℕ) :
    legal (reroute a w) ∧ (available t (reroute a w) ↔ available t w) := by
  rcases w with _|(_|_) <;> simp [reroute,legal,available]

theorem decode_read (a : α) (b : Fin g → Bool) (x : α → Bool)
    (z : Fin g → Bool) (w : Wire α g) :
    decode b w (MCSP613.read x (fun j => xor (z j) (b j)) (reroute a w)) =
    MCSP613.read x z w := by
  rcases w with _|(j|_) <;> simp [decode,reroute,MCSP613.read]

theorem selected (a : α) (c : Net α g) (hc : Ordered c) (j : Fin g)
    (out : c.2.1 = .inr (.inl j)) :
    ∃ d : Net α g, Ordered d ∧ Plain d ∧ eval d = eval c := by
  let b := fun i => if i = j then c.2.2 else false
  let d : Net α g := (fun i =>
    let v := c.1 i
    (reroute a v.1,reroute a v.2.1,fun r s =>
      xor (v.2.2 (decode b v.1 r) (decode b v.2.1 s)) (b i)),.inr (.inl j),false)
  have hd : Ordered d := fun i =>
    ⟨(pin _ _ _).2.mpr (hc i).1,(pin _ _ _).2.mpr (hc i).2⟩
  refine ⟨d,hd,⟨rfl,trivial,fun i => ⟨(pin _ _ 0).1,(pin _ _ 0).1⟩⟩,?_⟩
  funext x
  apply (eval_iff hd x _).mpr
  let z := run c x g
  refine ⟨fun i => xor (z i) (b i),?_,?_⟩
  · intro i
    have eq := ((solve_iff hc x z).mpr rfl) i
    dsimp only [d]
    rw [decode_read,decode_read,eq]
  · simp [d,eval,out,MCSP613.read,z,b]

theorem literal (a : α) (f : Bool → Bool) :
    ∃ d : Net α 1, Ordered d ∧ Plain d ∧ eval d = fun x => f (x a) := by
  let d : Net α 1 := (fun _ => (.inl a,.inl a,fun r _ => f r),.inr (.inl 0),false)
  exact ⟨d,fun _ => ⟨trivial,trivial⟩,⟨rfl,trivial,fun _ => ⟨trivial,trivial⟩⟩,
    funext fun x => Bool.xor_false (f (x a))⟩

theorem positive (hn : 1 ≤ n) (hs : 1 ≤ s) (t : Table n) :
    Test n s t ↔ Small n s t := by
  rw [Exact526.small_iff]
  constructor
  · rintro ⟨k,hk,c,hc,_,he⟩
    exact ⟨k,hk,c,hc,he⟩
  rintro ⟨k,hk,c,hc,rfl⟩
  let a : Fin n := ⟨0,hn⟩
  rcases h : c.2.1 with i|(j|u)
  · obtain ⟨d,hd,p,e⟩ := literal i (fun v => xor v c.2.2)
    refine ⟨1,hs,d,hd,p,?_⟩
    funext x
    rw [e,eval,h]
    rfl
  · exact ⟨k,hk,selected a c hc j h⟩
  · obtain ⟨d,hd,p,e⟩ := literal a (fun _ => xor false c.2.2)
    refine ⟨1,hs,d,hd,p,?_⟩
    funext x
    rw [e,eval,h]
    rfl

theorem zero_difference (n : ℕ) :
    Small n 0 (fun _ => false) ∧ ¬Test n 0 (fun _ => false) := by
  constructor
  · rw [Exact526.small_iff]
    exact ⟨0,le_rfl,(Fin.elim0,.inr (.inr ()),false),fun i => Fin.elim0 i,rfl⟩
  rintro ⟨k,hk,c,_,⟨sgn,lg,_⟩,hh⟩
  have eq := congrFun hh (fun _ => true)
  rcases h : c.2.1 with i|(j|u)
  · simp [eval,h,sgn,MCSP613.read] at eq
  · have := j.isLt
    omega
  · rw [h] at lg
    exact lg

theorem full (ε : ℝ) (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {k : ℕ} (c : Reader n (n+1) k),
      Ordered c → (∀ s ≤ 2^n, ∀ t : Table n,
        eval c (Sum.elim t (encode (n+1) s)) = true ↔ Test n s t) →
      (2+1/316-ε) * ((2:ℝ)^n + ↑(n+1 : ℕ)) < Free526.cost c := by
  obtain ⟨N,h⟩ := Length526.paid_code (fun n => n+1) Length526.small_field
    (2+1/316-ε) (by linarith)
  refine ⟨max N 1,?_⟩
  intro n hn k c hc hv
  obtain ⟨a,b⟩ := max_le_iff.mp hn
  exact h n a c (encode (n+1) n)
    ⟨hc,fun t => (hv n Nat.lt_two_pow_self.le t).trans (positive b b t)⟩

end
end Plain526
#check Plain526.full
#print axioms Plain526.full
