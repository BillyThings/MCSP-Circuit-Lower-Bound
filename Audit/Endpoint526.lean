import Pass526

/-! A numerical control for endpoint overstatement. The integers below
are abstract sizes. No circuit witness is asserted or assumed. -/
namespace Endpoint526
noncomputable section
open MCSP613 Filter Topology
variable {n : ℕ}

def toy (n : ℕ) : ℕ := ⌈(2 + 1/316 : ℝ) * 2^n⌉₊ - 1

theorem range (n : ℕ) :
    (2 + 1/316 : ℝ) * 2^n - 1 ≤ toy n ∧
      (toy n : ℝ) < (2 + 1/316 : ℝ) * 2^n := by
  let a := (2 + 1/316 : ℝ) * 2^n
  have hp : 0 < a := by unfold a; positivity
  have hb : 1 ≤ ⌈a⌉₊ := Nat.ceil_pos.mpr hp
  change a - 1 ≤ ((⌈a⌉₊ - 1 : ℕ):ℝ) ∧ ((⌈a⌉₊ - 1 : ℕ):ℝ) < a
  rw [Nat.cast_sub hb, Nat.cast_one]
  exact ⟨sub_le_sub_right (Nat.le_ceil a) 1, sub_lt_iff_lt_add.mpr
    (Nat.ceil_lt_add_one hp.le)⟩

theorem strictly_below (n : ℕ) : (toy n : ℝ)/2^n < 2 + 1/316 :=
  (div_lt_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr (range n).2

/-- The full finite estimate, retaining its maximum with zero. -/
theorem finite_bound (hn : 112 ≤ n) :
    2 * (size n:ℝ) - 4 + max 0
      (((size n:ℝ) - 50 * desc n + 64) / (64 + 252/density (blocks n))) ≤ toy n := by
  obtain ⟨ht,h1⟩ := density_range (blocks_ge hn)
  have lb : (316:ℝ) ≤ 64 + 252/density (blocks n) := by
    have h : (252:ℝ) ≤ 252/density (blocks n) := (le_div_iff₀ ht).2 (by linarith)
    linarith
  have hd : (5:ℝ) ≤ desc n := by
    exact_mod_cast (show 5 ≤ desc n by unfold desc; nlinarith)
  have h : (size n:ℝ) - 50 * desc n + 64 ≤ size n := by linarith
  have he : ((size n:ℝ) - 50 * desc n + 64) / (64 + 252/density (blocks n)) ≤
      (size n:ℝ)/316 := by
    exact (div_le_div_of_nonneg_right h (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) lb)
  have hm := max_le (show (0:ℝ) ≤ size n / (316:ℝ) by positivity) he
  have eq : (size n:ℝ) = 2^n := by simp [size]
  linarith only [hm,eq,(range n).1]

theorem covers_floor (hn : 112 ≤ n) : Pass526.floor n ≤ (toy n : ℝ)/2^n := by
  have h := finite_bound hn
  simp only [size,Nat.cast_pow,Nat.cast_ofNat] at h
  have hp : 0 < (2:ℝ)^n := by positivity
  rw [Pass526.floor, le_div_iff₀ hp, add_mul, sub_mul, div_mul_cancel₀ _ hp.ne',
      div_mul_eq_mul_div, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  rw [show (2:ℝ)^n - (50 * desc n - 64) = (2:ℝ)^n - 50 * desc n + 64 by ring]
  exact le_trans (add_le_add le_rfl (le_max_right _ _)) h

theorem squeeze : Tendsto (fun n => (toy n : ℝ)/2^n) atTop (𝓝 (2 + 1/316)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' Pass526.floor_tend
    tendsto_const_nhds ?_ (Eventually.of_forall fun n => (strictly_below n).le)
  filter_upwards [eventually_ge_atTop 112] with n hn
  exact covers_floor hn

theorem gap351 (hn : 112 ≤ n) : 703 * 2^n ≤ 351 * toy n := by
  have hb : 100000 * n^2 ≤ 2^n := exponential_margin (by omega)
  have large : (100000:ℝ) ≤ 2^n := by
    exact_mod_cast (show 100000 ≤ 2^n by nlinarith)
  have h : 703 * (2:ℝ)^n ≤ 351 * (toy n : ℝ) := by
    linarith only [(range n).1,large]
  exact_mod_cast h

theorem gap513 (hn : 112 ≤ n) : 1027 * 2^n ≤ 513 * toy n := by
  linarith only [gap351 hn,Nat.zero_le (2^n : ℕ)]

end
end Endpoint526
#print axioms Endpoint526.squeeze
