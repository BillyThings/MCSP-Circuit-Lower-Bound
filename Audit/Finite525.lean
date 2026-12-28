import Bound316
import Finite524

/-! Two finite consequences of the improved coefficient. -/
namespace Finite525
open MCSP613
variable {n g : ℕ} {c : Decision n g}

theorem loss (hn : 112 ≤ n) :
    50 * (desc n:ℝ) - 64 + 4 * 513 ≤ (size n:ℝ) / 100000 := by
  have hd : (desc n:ℝ) ≤ 10 * (n:ℝ)^2 := by exact_mod_cast desc_bound (by omega : 2 ≤ n)
  have hm : 100000000 * (n:ℝ)^2 ≤ (size n:ℝ) := by exact_mod_cast Finite524.margin (by omega : 64 ≤ n)
  have large : (112:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem improve (hn : 112 ≤ n) (hc : Decides n c) (d : ℝ)
    (cap : 64 * density (blocks n) + 252 ≤ density (blocks n) * d) :
    (size n:ℝ) - (50 * desc n - 64) ≤ d * ((g:ℝ) - 2 * size n + 4) := by
  obtain ⟨he,h⟩ := Bound316.core hn hc
  apply le_of_mul_le_mul_left _ (density_range (blocks_ge hn)).1
  linarith only [h,mul_le_mul_of_nonneg_right cap he]

theorem all112 (hn : 112 ≤ n) (hc : Decides n c) : 1027 * 2^n ≤ 513 * g := by
  have hb : (4:ℝ) ≤ blocks n := by
    exact_mod_cast (show 4 ≤ blocks n from blocks_lower (b := 2) (by norm_num; exact hn))
  have hi : (blocks n : ℝ)⁻¹ ≤ 1/4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  have ht : (9:ℝ)/16 ≤ density (blocks n) := by unfold density; nlinarith
  have h := improve hn hc (512) (by linarith only [ht])
  have fin : 1027 * (size n:ℝ) ≤ 513 * (g:ℝ) := by
    linarith only [h,loss hn,Nat.cast_nonneg (α := ℝ) (size n)]
  change 1027 * size n ≤ 513 * g
  exact_mod_cast fin

theorem all1792 (hn : 1792 ≤ n) (hc : Decides n c) : 703 * 2^n ≤ 351 * g := by
  have big : 112 ≤ n := by omega
  have hb : (16:ℝ) ≤ blocks n := by
    exact_mod_cast (show 16 ≤ blocks n from blocks_lower (b := 4) (by norm_num; exact hn))
  have hi : (blocks n : ℝ)⁻¹ ≤ 1/16 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  have ht : (225:ℝ)/256 ≤ density (blocks n) := by unfold density; nlinarith
  have h := improve big hc (8768/25) (by linarith only [ht])
  have fin : 703 * (size n:ℝ) ≤ 351 * (g:ℝ) := by
    linarith only [h,loss big,Nat.cast_nonneg (α := ℝ) (size n)]
  change 703 * size n ≤ 351 * g
  exact_mod_cast fin

theorem minimum351 (hn : 1792 ≤ n) : 703 * 2^n ≤ 351 * minG n := by
  obtain ⟨d,hd⟩ := minG_spec n
  exact all1792 hn hd.1
end Finite525
#check Finite525.all112
#check Finite525.all1792
#print axioms Finite525.minimum351
