import MCSP613.Bridge
import MCSP613.Predict

/-!
The finite and asymptotic consequences. The two geometric premises are
explicit arguments to the final theorems. The asymptotic
claim uses extended nonnegative reals so ratios may diverge to +∞.
-/
namespace MCSP613
noncomputable section
open Filter Topology
open scoped Classical
variable {n g : ℕ}

def blocks (n : ℕ) := 2 ^ Nat.log 4 (n / 7)

theorem blocks_fit (hn : 112 ≤ n) : 7 * blocks n ^ 2 ≤ n := by
  have h := Nat.pow_log_le_self 4 (show n / 7 ≠ 0 by omega)
  unfold blocks
  rw [← pow_mul, Nat.mul_comm (Nat.log 4 (n / 7)), pow_mul]
  norm_num
  omega

theorem blocks_lower {b : ℕ} (h : 7 * 4^b ≤ n) : 2^b ≤ blocks n := by
  exact Nat.pow_le_pow_right (by decide) (Nat.le_log_of_pow_le (by decide : 1 < 4)
    ((Nat.le_div_iff_mul_le (by decide : 0 < 7)).mpr (by omega)))

theorem blocks_ge (hn : 112 ≤ n) : 2 ≤ blocks n :=
  le_trans (by decide : 2 ≤ 2^2) (blocks_lower (by norm_num; exact hn))

theorem desc_bound (hn : 2 ≤ n) : desc n ≤ 10 * n^2 := by
  have hp (k : ℕ) : 2*k+2 ≤ 2^(k+1) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ _ (k+1)]
      omega
  have hl := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp (hp n)
  unfold desc
  nlinarith

theorem exponential_margin (hn : 32 ≤ n) : 100000 * n^2 ≤ size n := by
  unfold size
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

/-- Data to be justified for a *minimum* exact circuit. No field
contains the final bound, an asymptotic comparison, or the 613 constant. -/
structure Evidence (c : Decision n g) where
  layout : Layout c
  deletion : Deletions g (blocks n) (direct c)
  cut : Cut c
  requests : Requests cut

/-- These intermediate estimates are discharged in Closed.lean. -/
def ResidualClaim : Prop := ∀ n, 112 ≤ n → ResidualPrice n (blocks n)
def ExceptionClaim : Prop :=
  ∀ {n g : ℕ} (c : Decision n g), 112 ≤ n → Optimal n c → ExceptionBudget c

theorem desc_small (hn : 112 ≤ n) : desc n + 1 < size n := by
  have h := desc_bound (by omega : 2 ≤ n)
  have h' := exponential_margin (by omega : 32 ≤ n)
  nlinarith

/-- Section 5, including the construction of the cut and backward requests.
This result does not assume the deletion argument. -/
theorem optimal_tradeoff {c : Decision n g} (hc : Optimal n c) :
    (size n : ℝ) ≤ 37 * ((g:ℝ) - 2 * size n + 4) + 36 * p c + 81 * desc n - 109 := by
  obtain ⟨v⟩ := layout_exists hc
  obtain ⟨d,hs,_⟩ := cut_exists hc.1 v
  obtain ⟨R⟩ := requests_exist hc d hs
  exact total_variation_bound hc.1 v R

theorem assemble (price : ResidualClaim) (budget : ExceptionClaim) (c : Decision n g) (hn : 112 ≤ n)
    (hc : Optimal n c) : Nonempty (Evidence c) := by
  obtain ⟨v⟩ := layout_exists hc
  obtain ⟨D⟩ := deletions_exist hc (desc_small hn) (price n hn) (budget c hn hc)
  obtain ⟨d,hs,_⟩ := cut_exists hc.1 v
  obtain ⟨R⟩ := requests_exist hc d hs
  exact ⟨⟨v,D,d,R⟩⟩

/-- Cross-multiplied finite estimate from §5. No rounding or floats. -/
theorem core {c : Decision n g} (hn : 112 ≤ n) (hc : Decides n c) (E : Evidence c) :
    let t := density (blocks n)
    let e := (g:ℝ) - 2 * size n + 4
    0 ≤ e ∧ t * size n ≤ (109*t + 504) * e + t * (81 * desc n + 467) := by
  obtain ⟨he,hp⟩ := direct_bound (blocks_ge hn) E.deletion
  have cover := total_variation_bound hc E.layout E.requests
  have ht := (density_range (blocks_ge hn)).1
  change density (blocks n) * ((p c:ℝ) - 16 - 2 * (g - 2 * (size n:ℝ) + 4)) ≤ _ at hp
  refine ⟨he,?_⟩
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left cover ht.le, hp]

theorem finite_formula {c : Decision n g} (hn : 112 ≤ n) (hc : Decides n c) (E : Evidence c) :
    let t := density (blocks n)
    2 * (size n:ℝ) - 4 + max 0
      (((size n:ℝ) - 81 * desc n - 467) / (109 + 504/t)) ≤ g := by
  let t := density (blocks n)
  have ht : 0 < t := (density_range (blocks_ge hn)).1
  have hpos : 0 < 109 + 504/t := by positivity
  obtain ⟨he,h⟩ := core hn hc E
  dsimp only
  rw [← le_sub_iff_add_le', max_le_iff]
  refine ⟨by linarith,?_⟩
  apply (div_le_iff₀ hpos).mpr
  apply le_of_mul_le_mul_left _ ht
  change t * _ ≤ t * (_ * (109 + 504/t))
  have eq : t * (109 + 504/t) = t * 109 + 504 := by
    rw [mul_add, mul_div_cancel₀ _ ht.ne']
  conv_rhs => rw [mul_left_comm, eq]
  unfold t
  linarith only [h]

theorem estimate700 {c : Decision n g} (hn : 4096 ≤ n) (hc : Decides n c)
    (E : Evidence c) : 1401 * size n ≤ 700 * g := by
  have h : 112 ≤ n := by omega
  have hb : (16:ℝ) ≤ blocks n := by
    exact_mod_cast (show 16 ≤ blocks n from blocks_lower (b := 4) (by norm_num; omega))
  have hi : ((blocks n : ℝ))⁻¹ ≤ 1/16 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  let t := density (blocks n)
  have ht : (225:ℝ)/256 ≤ t := by
    unfold t density
    nlinarith
  obtain ⟨e0,eq⟩ := core h hc E
  have err : 81 * (desc n : ℝ) + 467 + 4 * 683 ≤ (size n : ℝ) / 100 := by
    have hd : (desc n:ℝ) ≤ 10 * (n:ℝ)^2 := by exact_mod_cast desc_bound (by omega : 2 ≤ n)
    have hm : 100000 * (n:ℝ)^2 ≤ (size n:ℝ) := by
      exact_mod_cast exponential_margin (by omega : 32 ≤ n)
    have hn' : (32:ℝ) ≤ n := by exact_mod_cast (show 32 ≤ n by omega)
    nlinarith
  have step : (size n:ℝ) - (81 * desc n + 467) ≤ 683 * ((g:ℝ) - 2 * size n + 4) := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < t)
    have ht' : 109 * t + 504 ≤ t * 683 := by linarith
    have h' := mul_le_mul_of_nonneg_right ht' e0
    unfold t at *
    linarith only [eq,h']
  have fin : 1401 * (size n:ℝ) ≤ 700 * (g:ℝ) := by
    linarith only [err,step,Nat.cast_nonneg (α := ℝ) (size n)]
  exact_mod_cast fin

/-- Choosing the smallest available capacity loses no generality. -/
theorem exists_optimal {c : Decision n g} (hc : Decides n c) :
    ∃ k ≤ g, ∃ d : Decision n k, Optimal n d := by
  have h : ∃ k, ∃ d : Decision n k, Decides n d := ⟨g,c,hc⟩
  obtain ⟨d,hd⟩ := Nat.find_spec h
  exact ⟨Nat.find h, Nat.find_min' h ⟨c,hc⟩, d, hd, fun d' hd' => Nat.find_min' h ⟨d',hd'⟩⟩

theorem finite700 (price : ResidualClaim) (budget : ExceptionClaim) (hn : 4096 ≤ n) {c : Decision n g}
    (hc : Decides n c) : 1401 * 2^n ≤ 700 * g := by
  obtain ⟨k,hk,d,hd⟩ := exists_optimal hc
  obtain ⟨E⟩ := assemble price budget d (by omega) hd
  exact (estimate700 hn hd.1 E).trans (Nat.mul_le_mul_left 700 hk)

def floorRatio (n : ℕ) : ℝ :=
  2 + density (blocks n) / 613 - 8 * ((n:ℝ)^2 / 2^n)

theorem ratio_bound {c : Decision n g} (hn : 112 ≤ n) (hc : Decides n c)
    (E : Evidence c) : floorRatio n ≤ g / (size n : ℝ) := by
  have hsize : (size n:ℝ) = 2^n := by simp [size]
  have hp : 0 < (size n:ℝ) := by rw [hsize]; positivity
  have ht := (density_range (blocks_ge hn)).2
  obtain ⟨e0,h⟩ := core hn hc E
  have he := mul_le_mul_of_nonneg_right ht e0
  have hb := mul_le_mul_of_nonneg_right ht
    (by positivity : (0:ℝ) ≤ 81 * (desc n:ℝ) + 467)
  have hd : (desc n:ℝ) ≤ 10 * (n:ℝ)^2 := by exact_mod_cast desc_bound (by omega : 2 ≤ n)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  unfold floorRatio
  rw [← hsize, le_div_iff₀ hp, sub_mul, mul_assoc 8, div_mul_cancel₀ _ hp.ne']
  nlinarith only [h,he,hb,hd,hn']

theorem blocks_tend : Tendsto (fun n => (blocks n:ℝ)) atTop atTop := by
  have hh : Tendsto blocks atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (7 * 4^b)] with n hn
    exact (Nat.lt_two_pow_self (n := b)).le.trans (blocks_lower hn)
  exact tendsto_natCast_atTop_atTop.comp hh

theorem floor_tend : Tendsto floorRatio atTop (𝓝 (2 + 1/613)) := by
  have h0 : Tendsto (fun n => (blocks n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp blocks_tend
  have ht : Tendsto (fun n => density (blocks n)) atTop (𝓝 1) := by
    simpa [density] using ((tendsto_const_nhds (x := (1:ℝ))).sub h0).pow 2
  have hp := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)
  simpa [floorRatio] using
    ((tendsto_const_nhds (x := (2:ℝ))).add (ht.div_const 613)).sub (hp.const_mul 8)

/-- Epsilon form. It quantifies over *every* decision circuit separately
at every sufficiently large length, with no advice or uniformity limit. -/
theorem eventual613 (price : ResidualClaim) (budget : ExceptionClaim) (r : ℝ) (hr : r < 2 + 1/613) :
    ∀ᶠ n in atTop, ∀ {g : ℕ} {c : Decision n g}, Decides n c → r < (g:ℝ) / 2^n := by
  filter_upwards [eventually_ge_atTop 112, floor_tend.eventually_const_lt hr] with n hn hh
  intro g c hc
  obtain ⟨k,hk,d,hd⟩ := exists_optimal hc
  obtain ⟨E⟩ := assemble price budget d hn hd
  have h := hh.trans_le (ratio_bound hn hd.1 E)
  simp only [size,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))

/-- The lower limit is taken in the extended nonnegative reals.
This includes the possibility of superlinear growth. -/
theorem liminf613 (price : ResidualClaim) (budget : ExceptionClaim) (G : ℕ → ℕ)
    (family : ∀ n, ∃ c : Decision n (G n), Decides n c) :
    ENNReal.ofReal (2 + 1/613) ≤
      liminf (fun n => ENNReal.ofReal ((G n : ℝ) / 2^n)) atTop := by
  have h := (ENNReal.continuous_ofReal.tendsto _).comp floor_tend
  rw [← h.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 112] with n hn
  obtain ⟨c,hc⟩ := family n
  obtain ⟨k,hk,d,hd⟩ := exists_optimal hc
  obtain ⟨E⟩ := assemble price budget d hn hd
  apply ENNReal.ofReal_le_ofReal
  have he := ratio_bound hn hd.1 E
  simp only [size,Nat.cast_pow,Nat.cast_ofNat] at he
  exact he.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))

end
end MCSP613
