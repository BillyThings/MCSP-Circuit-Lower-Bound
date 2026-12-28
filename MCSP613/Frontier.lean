import MCSP613.Destinations
import MCSP613.Bound

/-! Public entry points. This file separates the unconditional tradeoff,
the two geometric claims, and the consequences that depend on both. -/
namespace MCSP613
noncomputable section
open Filter Topology
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

/-- No geometric premises. A minimum circuit with at most 16/613 of
the raw positions incident to a nonlinear gate already obeys this
finite estimate, even without the first-destination argument. -/
theorem few_direct (hc : Optimal n c) (hp : 613 * p c ≤ 16 * size n) :
    (2 + 1/613 : ℝ) * size n - (81 * (desc n : ℝ) + 39)/37 ≤ g := by
  have h : 613 * (p c : ℝ) ≤ 16 * size n := by exact_mod_cast hp
  linarith only [optimal_tradeoff hc,h]

/-- A version of the asymptotic coefficient proved without either geometric
claim. Any infinite sequence of violations with a fixed positive gap
must eventually have more than 16/613 of the inputs in direct. -/
theorem few_direct_eventual (r : ℝ) (hr : r < 2 + 1/613) :
    ∀ᶠ n in atTop, ∀ {g : ℕ} {c : Decision n g}, Optimal n c →
      613 * p c ≤ 16 * size n → r < (g:ℝ) / 2^n := by
  have hp := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : 1 < (2:ℝ))
  have ht : Tendsto (fun n : ℕ => 2 + 1/613 - 23 * ((n:ℝ)^2 / 2^n))
      atTop (𝓝 (2 + 1/613 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (2 + 1/613:ℝ))).sub (hp.const_mul 23)
  filter_upwards [eventually_ge_atTop 2,ht.eventually_const_lt hr] with n hn h
  intro g c hc hpc
  apply h.trans_le
  have hb : (desc n:ℝ) ≤ 10 * (n:ℝ)^2 := by exact_mod_cast desc_bound hn
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have he := few_direct hc hpc
  simp only [size,Nat.cast_pow,Nat.cast_ofNat] at he
  have hpos : 0 < (2:ℝ)^n := by positivity
  rw [le_div_iff₀ hpos,sub_mul,mul_assoc 23,div_mul_cancel₀ _ hpos.ne']
  nlinarith only [hb,hn',he]

theorem price_from_branches (h : BranchClaim) : ResidualClaim :=
  fun n hn => price_of_zero (b := Nat.log 4 (n / 7)) (blocks_fit hn) (zero_of_branches h hn)

theorem budget_from_branches (h : BranchClaim) (v : VisibilityClaim) : ExceptionClaim :=
  fun _ hn hc => exceptions_of_branches h v hn hc

/-- This finite estimate uses the two geometric claims. -/
theorem mcsp_finite_of_branches (h : BranchClaim) (v : VisibilityClaim)
    (hn : 112 ≤ n) (hc : Decides n c) :
    let t := density (blocks n)
    2 * (size n:ℝ) - 4 + max 0
      (((size n:ℝ) - 81 * desc n - 467) / (109 + 504/t)) ≤ g := by
  obtain ⟨k,hk,d,hd⟩ := exists_optimal hc
  obtain ⟨E⟩ := assemble (price_from_branches h) (budget_from_branches h v) d hn hd
  exact (finite_formula hn hd.1 E).trans (Nat.cast_le.mpr hk)

theorem mcsp700_of_branches (h : BranchClaim) (v : VisibilityClaim)
    (hn : 4096 ≤ n) (hc : Decides n c) : 1401 * 2^n ≤ 700 * g :=
  finite700 (price_from_branches h) (budget_from_branches h v) hn hc

/-- The intended asymptotic statement in epsilon form, with no chosen
circuit family and no requirement to produce a witness. -/
def Target613 : Prop :=
  ∀ r : ℝ, r < 2 + 1/613 →
    ∀ᶠ n in atTop, ∀ {g : ℕ} {c : Decision n g}, Decides n c → r < (g:ℝ) / 2^n

theorem mcsp613_of_branches (h : BranchClaim) (v : VisibilityClaim) : Target613 :=
  eventual613 (price_from_branches h) (budget_from_branches h v)

/-- Extended-real liminf form, allowing arbitrary nonuniform families. -/
theorem mcsp613_liminf (h : BranchClaim) (v : VisibilityClaim) (G : ℕ → ℕ)
    (family : ∀ n, ∃ d : Decision n (G n), Decides n d) :
    ENNReal.ofReal (2 + 1/613) ≤
      liminf (fun n => ENNReal.ofReal ((G n : ℝ) / 2^n)) atTop :=
  liminf613 (price_from_branches h) (budget_from_branches h v) G family

end
end MCSP613
