import Select522

import Trade523

/-! Propagate the complement-paired estimate through the finite and
asymptotic bounds. This route uses the earlier direct-input estimate
and the existing cut, rank, sparse and request results. -/
namespace Bound391
noncomputable section
open MCSP613 Filter Topology
variable {n g : ℕ} {c : Decision n g}

theorem core (hn : 112 ≤ n) (hc : Decides n c) :
    let t := density (blocks n)
    let e := (g:ℝ) - 2 * size n + 4
    0 ≤ e ∧ t * size n ≤ (79*t + 312) * e + t * (59 * desc n - 79) := by
  obtain ⟨k,hk,d,hd⟩ := exists_optimal hc
  obtain ⟨he,hp⟩ := Select522.direct12 hn hd
  have h : (size n:ℝ) ≤ 27 * ((k:ℝ) - 2 * size n + 4) + 26 * p d + 59 * desc n - 79 := by
    linarith only [Trade523.tradeoff hd, Nat.cast_nonneg (α := ℝ) (F d)]
  have ht := (density_range (blocks_ge hn)).1
  have kg : (k:ℝ) ≤ g := by exact_mod_cast hk
  dsimp only
  refine ⟨by linarith only [kg,he],?_⟩
  have ext := mul_le_mul_of_nonneg_left kg
    (show 0 ≤ 79 * density (blocks n) + 312 by positivity)
  linarith only [mul_le_mul_of_nonneg_left h ht.le, hp, ext]

theorem finite_bound (hn : 112 ≤ n) (hc : Decides n c) :
    let t := density (blocks n)
    2 * (size n:ℝ) - 4 + max 0
      (((size n:ℝ) - 59 * desc n + 79) / (79 + 312/t)) ≤ g := by
  let t := density (blocks n)
  have ht : 0 < t := (density_range (blocks_ge hn)).1
  have hpos : 0 < 79 + 312/t := by positivity
  obtain ⟨he,h⟩ := core hn hc
  dsimp only
  rw [← le_sub_iff_add_le',max_le_iff]
  refine ⟨by linarith,?_⟩
  apply (div_le_iff₀ hpos).mpr
  apply le_of_mul_le_mul_left _ ht
  change t * _ ≤ t * (_ * (79 + 312/t))
  have eq : t * (79 + 312/t) = t * 79 + 312 := by
    rw [mul_add, mul_div_cancel₀ _ ht.ne']
  conv_rhs => rw [mul_left_comm, eq]
  unfold t
  linarith only [h]

def floor391 (n : ℕ) : ℝ := 2 + density (blocks n) / 391 - 8 * ((n:ℝ)^2 / 2^n)

theorem ratio (hn : 112 ≤ n) (hc : Decides n c) :
    floor391 n ≤ (g:ℝ) / 2^n := by
  have hsize : (size n:ℝ) = 2^n := by simp [size]
  have hg : 0 < (size n:ℝ) := by rw [hsize]; positivity
  obtain ⟨ht,h1⟩ := density_range (blocks_ge hn)
  obtain ⟨e0,h⟩ := core hn hc
  have he := mul_le_mul_of_nonneg_right h1 e0
  have hb := mul_le_mul_of_nonneg_right h1
    (by positivity : (0:ℝ) ≤ 59 * (desc n:ℝ))
  have hd : (desc n:ℝ) ≤ 10 * (n:ℝ)^2 := by exact_mod_cast desc_bound (by omega : 2 ≤ n)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  unfold floor391
  rw [← hsize, le_div_iff₀ hg, sub_mul, mul_assoc 8, div_mul_cancel₀ _ hg.ne']
  nlinarith only [h,he,hb,hd,hn',ht]

theorem floor_tend : Tendsto floor391 atTop (𝓝 (2 + 1/391)) := by
  have h0 : Tendsto (fun n => (blocks n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp blocks_tend
  have ht : Tendsto (fun n => density (blocks n)) atTop (𝓝 1) := by
    simpa [density] using ((tendsto_const_nhds (x := (1:ℝ))).sub h0).pow 2
  have hp := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)
  simpa [floor391] using
    ((tendsto_const_nhds (x := (2:ℝ))).add (ht.div_const 391)).sub (hp.const_mul 8)

theorem mcsp391 (r : ℝ) (hr : r < 2 + 1/391) :
    ∀ᶠ m in atTop, ∀ {k : ℕ} {d : Decision m k}, Decides m d → r < (k:ℝ) / 2^m := by
  filter_upwards [eventually_ge_atTop 112, floor_tend.eventually_const_lt hr] with m hn h
  intro k d hd
  exact h.trans_le (ratio hn hd)

theorem family_liminf (G : ℕ → ℕ)
    (family : ∀ m, ∃ d : Decision m (G m), Decides m d) :
    ENNReal.ofReal (2 + 1/391) ≤
      liminf (fun m => ENNReal.ofReal ((G m : ℝ) / 2^m)) atTop := by
  have h := (ENNReal.continuous_ofReal.tendsto _).comp floor_tend
  rw [← h.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 112] with m hm
  obtain ⟨d,hd⟩ := family m
  exact ENNReal.ofReal_le_ofReal (ratio hm hd)

theorem minimum_liminf :
    ENNReal.ofReal (2 + 1/391) ≤
      liminf (fun m => ENNReal.ofReal ((minG m : ℝ) / 2^m)) atTop :=
  family_liminf minG (fun m => by
    obtain ⟨d,hd⟩ := minG_spec m
    exact ⟨d,hd.1⟩)

theorem minimum_eventually (r : ℝ) (hr : r < 2 + 1/391) :
    ∀ᶠ m in atTop, r * 2^m < (minG m : ℝ) := by
  filter_upwards [mcsp391 r hr] with m h
  obtain ⟨d,hd⟩ := minG_spec m
  exact (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^m)).mp (h hd.1)

end
end Bound391
#check Bound391.finite_bound
#check Bound391.mcsp391
#check Bound391.minimum_liminf
#print axioms Bound391.mcsp391
#print axioms Bound391.minimum_liminf
