import Exact526
import Pass526

/-! From the fixed slice to a threshold field, with length normalisation. -/
namespace Length526
noncomputable section
open MCSP613 Filter Topology Exact526
variable {n g w : ℕ}

def scale (w : ℕ → ℕ) (n : ℕ) :=
  Pass526.floor n / (1 + (w n : ℝ) / 2^n)

theorem scale_tend (w : ℕ → ℕ)
    (hw : Tendsto (fun n => (w n : ℝ) / 2^n) atTop (𝓝 0)) :
    Tendsto (scale w) atTop (𝓝 (2 + 1/316)) := by
  have d := (tendsto_const_nhds (x := (1:ℝ))).add hw
  rw [add_zero] at d
  simpa only [div_one] using Pass526.floor_tend.div d (by norm_num)

theorem small_field : Tendsto (fun n : ℕ => ((n+1 : ℕ):ℝ) / 2^n) atTop (𝓝 0) := by
  have a := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  have b := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  simpa only [Nat.cast_add,Nat.cast_one,add_div,pow_one,zero_add] using a.add b

theorem scale_le (w : ℕ → ℕ) {k : ℕ} (hr : Pass526.floor n ≤ (k:ℝ)/2^n) :
    scale w n ≤ (k:ℝ)/(2^n + w n) := by
  have den : (1:ℝ) + w n / (2:ℝ)^n > 0 := by positivity
  have h : (2:ℝ)^n * (1 + (w n:ℝ)/2^n) = 2^n + w n := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
  unfold scale
  refine (div_le_div_of_nonneg_right hr den.le).trans_eq ?_
  rw [div_div, h]

theorem paid_ratio (w : ℕ → ℕ) {c : Reader n (w n) g} {b : Fin (w n) → Bool}
    (hn : 112 ≤ n) (h : AtCode c b) :
    scale w n ≤ (Free526.cost c:ℝ)/(2^n + w n) := by
  obtain ⟨_,hd⟩ := paid h
  exact scale_le w (Pass526.ratio hn hd)

theorem paid_code (w : ℕ → ℕ)
    (hw : Tendsto (fun n => (w n : ℝ)/2^n) atTop (𝓝 0))
    (r : ℝ) (hr : r < 2+1/316) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {k : ℕ} (c : Reader n (w n) k) (b : Fin (w n) → Bool),
      AtCode c b → r * ((2:ℝ)^n + w n) < Free526.cost c := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 112,(scale_tend w hw).eventually_const_lt hr] with n hn low
  intro k c b hc
  exact (lt_div_iff₀ (by positivity : (0:ℝ) < 2^n + w n)).mp
    (low.trans_le (paid_ratio w hn hc))

theorem full_uniform (ε : ℝ) (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {k : ℕ} (c : Reader n (n+1) k),
      Full n c → (2+1/316-ε) * ((2:ℝ)^n + ↑(n+1 : ℕ)) < Free526.cost c := by
  obtain ⟨N,h⟩ := paid_code (fun n => n+1) small_field (2+1/316-ε) (by linarith)
  exact ⟨N,fun n hn {_} c hc => h n hn c _ (has_slice hc)⟩

theorem family (G : ℕ → ℕ)
    (hf : ∀ᶠ n in atTop, ∃ c : Reader n (n+1) (G n), Full n c) :
    ENNReal.ofReal (2 + 1/316) ≤
      liminf (fun n => ENNReal.ofReal ((G n : ℝ) / (2^n + ↑(n+1 : ℕ)))) atTop := by
  have h := (ENNReal.continuous_ofReal.tendsto _).comp (scale_tend (fun n => n+1) small_field)
  rw [← h.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 112,hf] with n hn witness
  obtain ⟨_,hc⟩ := witness
  obtain ⟨d,hd⟩ := transfer hc
  exact ENNReal.ofReal_le_ofReal (scale_le (fun n => n+1) (Pass526.ratio hn hd))

theorem variable_liminf :
    ENNReal.ofReal (2 + 1/316) ≤
      liminf (fun n => ENNReal.ofReal ((least n : ℝ) / (2^n + ↑(n+1 : ℕ)))) atTop :=
  family least (Eventually.of_forall fun n => (least_spec n).1)

theorem fixed_uniform (ε : ℝ) (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {k : ℕ} (c : Decision n k),
      Decides n c → (2+1/316-ε) * (2:ℝ)^n < Free526.cost c := by
  obtain ⟨N,h⟩ := eventually_atTop.mp (Pass526.eventually_below (2+1/316-ε) (by linarith))
  refine ⟨N,?_⟩
  intro n hn k c hc
  obtain ⟨d,hd,e⟩ := Free526.exact_cost c hc.1
  have hh : Decides n d := ⟨hd,by rw [e]; exact hc.2⟩
  exact (lt_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mp (h n hn hh)

end
end Length526
#check Length526.fixed_uniform
#check Length526.full_uniform
#check Length526.variable_liminf
#print axioms Length526.variable_liminf
