import Bound361
import Finite523
import Derivative523
import Sharp524

/-! Two finite consequences of the improved coefficient. -/
namespace Finite524
open MCSP613
variable {n g : ℕ} {c : Decision n g}

theorem margin (hn : 64 ≤ n) : 100000000 * n^2 ≤ size n := by
  unfold size
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

theorem loss (hn : 112 ≤ n) :
    57 * (desc n:ℝ) - 73 + 4 * 586 ≤ (size n:ℝ) / 100000 := by
  have hd : (desc n:ℝ) ≤ 10 * (n:ℝ)^2 := by exact_mod_cast desc_bound (by omega : 2 ≤ n)
  have hm : 100000000 * (n:ℝ)^2 ≤ (size n:ℝ) := by exact_mod_cast margin (by omega : 64 ≤ n)
  have large : (112:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem improve (hn : 112 ≤ n) (hc : Decides n c) (d : ℝ)
    (cap : 73 * density (blocks n) + 288 ≤ density (blocks n) * d) :
    (size n:ℝ) - (57 * desc n - 73) ≤ d * ((g:ℝ) - 2 * size n + 4) := by
  obtain ⟨he,h⟩ := Bound361.core hn hc
  apply le_of_mul_le_mul_left _ (density_range (blocks_ge hn)).1
  linarith only [h,mul_le_mul_of_nonneg_right cap he]

theorem all112 (hn : 112 ≤ n) (hc : Decides n c) : 1173 * 2^n ≤ 586 * g := by
  have hb : (4:ℝ) ≤ blocks n := by
    exact_mod_cast (show 4 ≤ blocks n from blocks_lower (b := 2) (by norm_num; exact hn))
  have hi : (blocks n : ℝ)⁻¹ ≤ 1/4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  have ht : (9:ℝ)/16 ≤ density (blocks n) := by unfold density; nlinarith
  have h := improve hn hc (585) (by linarith only [ht])
  have fin : 1173 * (size n:ℝ) ≤ 586 * (g:ℝ) := by
    linarith only [h,loss hn,Nat.cast_nonneg (α := ℝ) (size n)]
  change 1173 * size n ≤ 586 * g
  exact_mod_cast fin

theorem all1792 (hn : 1792 ≤ n) (hc : Decides n c) : 803 * 2^n ≤ 401 * g := by
  have big : 112 ≤ n := by omega
  have hb : (16:ℝ) ≤ blocks n := by
    exact_mod_cast (show 16 ≤ blocks n from blocks_lower (b := 4) (by norm_num; exact hn))
  have hi : (blocks n : ℝ)⁻¹ ≤ 1/16 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  have ht : (225:ℝ)/256 ≤ density (blocks n) := by unfold density; nlinarith
  have h := improve big hc (10017/25) (by linarith only [ht])
  have fin : 803 * (size n:ℝ) ≤ 401 * (g:ℝ) := by
    linarith only [h,loss big,Nat.cast_nonneg (α := ℝ) (size n)]
  change 803 * size n ≤ 401 * g
  exact_mod_cast fin

theorem minimum401 (hn : 1792 ≤ n) : 803 * 2^n ≤ 401 * minG n := by
  obtain ⟨d,hd⟩ := minG_spec n
  exact all1792 hn hd.1
end Finite524
#check Finite524.all112
#check Finite524.all1792
#print axioms Finite524.minimum401
