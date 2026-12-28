import MCSP613.Variation

/-! Affine probes actually belong to MCSP[n]. Orthogonality is proved
by flipping one mask coordinate. There is no probabilistic oracle. -/
namespace MCSP613
noncomputable section
open Finset
abbrev Sample (n : ℕ) := Address n × Bool
variable {n : ℕ}

def previous (k : ℕ) (hk : k ≤ n) : Wire (Fin n) n :=
  if h : 0 < k then .inr (.inl ⟨k-1, by omega⟩) else .inr (.inr ())

def generator (s : Sample n) : Net (Fin n) n :=
  (fun i => (previous i.val i.isLt.le, .inl i, fun a b => xor a (s.1 i && b)),
   previous n le_rfl, s.2)

theorem generator_ordered (s : Sample n) : Ordered (generator s) := by
  intro i
  refine ⟨?_, trivial⟩
  change available i.val (previous i.val i.isLt.le)
  unfold previous
  split
  · simp only [available]; omega
  · trivial

def probe (s : Sample n) : Table n := eval (generator s)
theorem probe_yes (s : Sample n) : Yes n (probe s) :=
  ⟨generator s, generator_ordered s, rfl⟩

private theorem partial_product (s : Sample n) (x : Address n) (k : ℕ) (hk : k ≤ n) :
    signBit (read x (run (generator s) x k) (previous k hk)) =
      ∏ j ∈ range k, if hj : j < n then signBit (s.1 ⟨j,hj⟩ && x ⟨j,hj⟩) else 1 := by
  induction k with
  | zero => simp [previous, read, signBit]
  | succ k ih =>
    rw [prod_range_succ, dif_pos (show k < n from hk)]
    have prev : previous (k+1) hk = .inr (.inl ⟨k, hk⟩) := by simp [previous]
    rw [prev]
    change signBit (xor (read x (run (generator s) x k) (previous k (by omega)))
      (s.1 ⟨k,hk⟩ && x ⟨k,hk⟩)) = _
    rw [sign_xor, ih]

theorem probe_sign (s : Sample n) (x : Address n) :
    signBit (probe s x) = (∏ i, signBit (s.1 i && x i)) * signBit s.2 := by
  unfold probe eval
  rw [sign_xor, prod_fin_eq_prod_range]
  exact congrArg (· * signBit s.2) (partial_product s x n le_rfl)

private theorem zero_mean_of_flip {Ω : Type} [Fintype Ω] (f : Ω → ℝ)
    (flip : Ω → Ω) (inv : Function.Involutive flip) (h : ∀ w, f (flip w) = -f w) :
    avg f = 0 := by
  let e : Ω ≃ Ω := ⟨flip, flip, inv, inv⟩
  have hs : ∑ w, f w = ∑ w, -f w := Fintype.sum_equiv e f (fun w => -f w)
    (fun w => by change f w = -f (flip w); rw [h, neg_neg])
  rw [sum_neg_distrib] at hs
  have : ∑ w, f w = 0 := by linarith
  simp [avg, this]

theorem probe_centred (x : Address n) :
    avg (fun s : Sample n => signBit (probe s x)) = 0 := by
  apply zero_mean_of_flip _ (fun s => (s.1, !s.2))
  · intro s; simp
  · rintro ⟨a,b⟩
    simp only [probe_sign]
    cases b <;> simp [signBit]

def flipAt (i : Fin n) (s : Sample n) : Sample n :=
  ((fun j => if j = i then !s.1 j else s.1 j), s.2)

theorem flipAt_twice (i : Fin n) : Function.Involutive (flipAt i) := by
  intro s
  apply Prod.ext
  · funext j; by_cases h : j = i <;> simp [flipAt,h]
  · rfl

theorem flip_sign (x : Address n) (i : Fin n) (s : Sample n) :
    signBit (probe (flipAt i s) x) = signBit (probe s x) * signBit (x i) := by
  rw [probe_sign, probe_sign]
  have factor (j : Fin n) :
      signBit ((flipAt i s).1 j && x j) =
        signBit (s.1 j && x j) * (if i = j then signBit (x i) else 1) := by
    by_cases h : i = j
    · subst j
      simp only [flipAt, if_true]
      cases s.1 i <;> cases x i <;> norm_num [signBit]
    · simp [flipAt, h, Ne.symm h]
  simp_rw [factor]
  rw [prod_mul_distrib, prod_ite_eq (b := fun _ => signBit (x i)), if_pos (mem_univ i)]
  change _ * _ * signBit s.2 = _
  ring

theorem probe_orth (x y : Address n) :
    avg (fun s : Sample n => signBit (probe s x) * signBit (probe s y)) =
    if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    simp only [if_true, ← pow_two, sign_sq, avg_const]
  rw [if_neg h]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! e; exact h (funext e)
  apply zero_mean_of_flip _ (flipAt i) (flipAt_twice i)
  intro s
  simp only [flip_sign]
  have hs : signBit (x i) * signBit (y i) = -1 := by
    revert hi; cases x i <;> cases y i <;> norm_num [signBit]
  linear_combination signBit (probe s x) * signBit (probe s y) * hs

theorem affine_saving (s : Finset (Address n)) (h : Sample n → Bool) :
    (∑ x ∈ s, (1/2 - variation (fun w => xor (probe w x) (h w)))) ≤ variation h :=
  supplier_saving s h (fun x w => probe w x) probe_centred probe_orth

theorem raw_variation (x : Address n) :
    variation (fun s => probe s x) = 1/2 := by
  simp [variation, probe_centred]

theorem pair_variation (x y : Address n) (h : x ≠ y) :
    variation (fun s => xor (probe s x) (probe s y)) = 1/2 := by
  simp [variation, probe_orth, h]

end
end MCSP613
