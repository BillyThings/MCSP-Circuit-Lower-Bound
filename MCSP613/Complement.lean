import MCSP613.Reserve

/-! Complementing the input costs no decision gates. Complementing
the generated truth table requires only the free output sign. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g b : ℕ} {c : Decision n g}

def opposite (t : Table n) : Table n := fun a => !(t a)

theorem yes_opposite (t : Table n) : Yes n (opposite t) ↔ Yes n t := by
  have one (u : Table n) (hu : Yes n u) : Yes n (opposite u) := by
    obtain ⟨d,hd,rfl⟩ := hu
    let e : Net (Fin n) n := (d.1,d.2.1,!d.2.2)
    refine ⟨e,hd,?_⟩
    funext x
    have he : run e x n = run d x n := by
      apply fixed_run (show Ordered e from hd)
      exact fun i => gate_eval hd x i
    unfold opposite eval
    rw [he]
    exact Bool.xor_not _ _
  have inv : opposite (opposite t) = t := by funext x; simp [opposite]
  exact ⟨fun h => inv ▸ one _ h,one t⟩

def inputSign : Site n g → Bool
  | .inl _ => true
  | _ => false

def negateInputs (c : Decision n g) : Decision n g :=
  (fun i => ((c.1 i).1,(c.1 i).2.1,fun a b =>
    (c.1 i).2.2 (xor a (inputSign (c.1 i).1)) (xor b (inputSign (c.1 i).2.1))),
    c.2.1,xor (inputSign c.2.1) c.2.2)

theorem negate_eval (hc : Ordered c) (t : Table n) :
    eval (negateInputs c) t = eval c (opposite t) := by
  have step (w : Site n g) : read (opposite t) (run c (opposite t) g) w =
      xor (read t (run c (opposite t) g) w) (inputSign w) := by
    rcases w with a | (i|o) <;> simp [opposite,read,inputSign]
  have he : run (negateInputs c) t g = run c (opposite t) g := by
    apply fixed_run (show Ordered (negateInputs c) from hc)
    intro i
    conv_lhs => rw [gate_eval hc,step,step]
    rfl
  unfold eval
  rw [he,step c.2.1,Bool.xor_assoc]
  rfl

/-- Restricted circuit estimate on a zero background. -/
def ZeroPrice (n : ℕ) : Prop :=
  ∀ (s : Finset (Address n)), Rich s → ∀ {r : ℕ} (d : Decision n r), Ordered d →
    (∀ t, pins s false t → (eval d t = true ↔ Yes n t)) →
      2 * size n ≤ r + 4 + 2 * s.card

theorem price_of_zero (h : 7 * (2^b)^2 ≤ n) (hz : ZeroPrice n) :
    ResidualPrice n (2^b) := by
  obtain ⟨label,hl⟩ := reserve_rich h
  refine ⟨label,?_⟩
  intro s bit hy r d hd he
  have hs := hl s hy
  cases bit with
  | false => exact hz s hs d hd he
  | true =>
    apply hz s hs (negateInputs d) hd
    intro t ht
    have hpin : pins s true (opposite t) := by
      intro x hx
      simp [opposite,ht x hx]
    rw [negate_eval hd,he _ hpin,yes_opposite]

end
end MCSP613
