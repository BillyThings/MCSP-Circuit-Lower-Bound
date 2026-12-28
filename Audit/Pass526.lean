import Trade525
import Select522
import MCSP613.Existence

/-! A fresh elimination and limit argument using the full finite fraction.
The only numerical inputs concerning optimal gates are the tradeoff and
the direct-port estimate, both evaluated at the very same minimiser. -/
namespace Pass526
noncomputable section
open MCSP613 Filter Topology
variable {n g : ℕ} {c : Decision n g}

def floor (n : ℕ) : ℝ :=
  2 - 4/(2:ℝ)^n + (1 - (50*(desc n:ℝ) - 64)/2^n)/(64 + 252/density (blocks n))

theorem eliminate {N D E P t : ℝ} (ht : 0 < t)
    (h1 : N ≤ 22*E + 21*P + 50*D - 64) (h2 : t * (P - 2*E) ≤ 12*E) :
    (N - (50*D - 64))/(64 + 252/t) ≤ E := by
  have h : P - 2*E ≤ 12*E/t := (le_div_iff₀ ht).2 ((mul_comm _ _).le.trans h2)
  apply (div_le_iff₀ (by positivity : 0 < 64 + 252/t)).2
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h,h1]

theorem minimum (hn : 112 ≤ n) :
    ((size n:ℝ) - (50*desc n - 64))/(64 + 252/density (blocks n))
      ≤ (minG n:ℝ) - 2*size n + 4 := by
  obtain ⟨d,hd⟩ := minG_spec n
  refine eliminate (density_range (blocks_ge hn)).1 ?_ (Select522.direct12 hn hd).2
  linarith only [Trade525.tradeoff hd, Trade524.nonneg hd.1,
    Nat.cast_nonneg (α := ℝ) (F d)]

theorem ratio (hn : 112 ≤ n) (hc : Decides n c) :
    floor n ≤ (g:ℝ)/2^n := by
  have hk : (minG n:ℝ) ≤ g := by
    obtain ⟨_,hd⟩ := minG_spec n
    exact Nat.cast_le.mpr (hd.2 c hc)
  have h := minimum hn
  simp only [size,Nat.cast_pow,Nat.cast_ofNat] at h
  have hp : 0 < (2:ℝ)^n := by positivity
  rw [floor, le_div_iff₀ hp, add_mul, sub_mul, div_mul_cancel₀ _ hp.ne',
      div_mul_eq_mul_div, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  linarith only [h,hk]

theorem small_description :
    Tendsto (fun n => (desc n:ℝ) / 2^n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 10 * ((n:ℝ)^2 / 2^n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 2
      (by norm_num : (1:ℝ) < 2)).const_mul 10
  apply squeeze_zero' _ _ h
  · exact Eventually.of_forall (fun n => by positivity)
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast desc_bound hn

theorem floor_tend : Tendsto floor atTop (𝓝 (2 + 1/316)) := by
  have hd : Tendsto (fun n : ℕ => (50*(desc n:ℝ)-64) / 2^n) atTop (𝓝 0) := by
    have h := (small_description.const_mul 50).sub
      ((tendsto_const_nhds (x := (64:ℝ))).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))
    simpa only [sub_div,mul_div_assoc,mul_zero,sub_zero] using h
  have ht : Tendsto (fun n => density (blocks n)) atTop (𝓝 1) := by
    have h := tendsto_inv_atTop_zero.comp blocks_tend
    simpa [Function.comp_def,density] using ((tendsto_const_nhds (x := (1:ℝ))).sub h).pow 2
  have left : Tendsto (fun n : ℕ => 2 - 4/(2:ℝ)^n) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).sub
      ((tendsto_const_nhds (x := (4:ℝ))).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))
  have den : Tendsto (fun n => 64 + 252/density (blocks n)) atTop (𝓝 316) := by
    have h := (tendsto_const_nhds (x := (64:ℝ))).add
      ((tendsto_const_nhds (x := (252:ℝ))).div ht (by norm_num))
    norm_num [Pi.div_def] at h
    exact h
  have num := (tendsto_const_nhds (x := (1:ℝ))).sub hd
  rw [sub_zero] at num
  exact left.add (num.div den (by norm_num))

theorem eventually_below (r : ℝ) (hr : r < 2 + 1/316) :
    ∀ᶠ n in atTop, ∀ {k : ℕ} {d : Decision n k}, Decides n d → r < (k:ℝ) / 2^n := by
  filter_upwards [eventually_ge_atTop 112, floor_tend.eventually_const_lt hr] with n hn h
  intro k d hd
  exact h.trans_le (ratio hn hd)

/-- The finite certificate itself never reaches the endpoint. This
does not rule out a better certificate for the actual gate count. -/
theorem floor_strict (hn : 112 ≤ n) : floor n < 2 + 1/316 := by
  have hd : (5:ℝ) ≤ desc n := by
    exact_mod_cast (show 5 ≤ desc n by unfold desc; nlinarith)
  obtain ⟨ht,h1⟩ := density_range (blocks_ge hn)
  have lb : (316:ℝ) ≤ 64 + 252/density (blocks n) := by
    have h : (252:ℝ) ≤ 252/density (blocks n) := (le_div_iff₀ ht).2 (by linarith)
    linarith
  unfold floor
  apply add_lt_add_of_lt_of_le (sub_lt_self _ (by positivity))
  have hnum : (1:ℝ) - (50 * desc n - 64) / 2^n ≤ 1 :=
    sub_le_self _ (div_nonneg (by linarith) (by positivity))
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (one_div_le_one_div_of_le (by norm_num) lb)

theorem family_liminf (G : ℕ → ℕ)
    (hf : ∀ᶠ n in atTop, ∃ d : Decision n (G n), Decides n d) :
    ENNReal.ofReal (2 + 1/316) ≤
      liminf (fun n => ENNReal.ofReal ((G n : ℝ) / 2^n)) atTop := by
  have h := (ENNReal.continuous_ofReal.tendsto _).comp floor_tend
  rw [← h.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 112,hf] with n hn witness
  obtain ⟨_,hd⟩ := witness
  exact ENNReal.ofReal_le_ofReal (ratio hn hd)

theorem minimum_liminf :
    ENNReal.ofReal (2 + 1/316) ≤
      liminf (fun n => ENNReal.ofReal ((minG n : ℝ) / 2^n)) atTop := by
  apply family_liminf
  apply Eventually.of_forall
  intro n
  obtain ⟨d,hd⟩ := minG_spec n
  exact ⟨d,hd.1⟩

end
end Pass526
#print axioms Pass526.eventually_below
#print axioms Pass526.minimum_liminf
