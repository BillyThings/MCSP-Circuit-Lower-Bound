import Bound541
import SixExample522

/-! Two finite consequences of the improved coefficient. -/
namespace Finite522
open MCSP613
variable {n g : ℕ} {c : Decision n g}

theorem margin (hn : 64 ≤ n) : 4000000 * n^2 ≤ size n := by
  unfold size
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

theorem loss (hn : 112 ≤ n) :
    81 * (desc n:ℝ) - 109 + 4 * 878 ≤ (size n:ℝ) / 3000 := by
  have hd : (desc n:ℝ) ≤ 10 * (n:ℝ)^2 := by exact_mod_cast desc_bound (by omega : 2 ≤ n)
  have hm : 4000000 * (n:ℝ)^2 ≤ (size n:ℝ) := by exact_mod_cast margin (by omega : 64 ≤ n)
  have large : (112:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem improve (hn : 112 ≤ n) (hc : Decides n c) (d : ℝ)
    (cap : 109 * density (blocks n) + 432 ≤ density (blocks n) * d) :
    (size n:ℝ) - (81 * desc n - 109) ≤ d * ((g:ℝ) - 2 * size n + 4) := by
  obtain ⟨he,h⟩ := Bound541.core hn hc
  apply le_of_mul_le_mul_left _ (density_range (blocks_ge hn)).1
  linarith only [h,mul_le_mul_of_nonneg_right cap he]

theorem all112 (hn : 112 ≤ n) (hc : Decides n c) : 1757 * 2^n ≤ 878 * g := by
  have hb : (4:ℝ) ≤ blocks n := by
    exact_mod_cast (show 4 ≤ blocks n from blocks_lower (b := 2) (by norm_num; exact hn))
  have hi : (blocks n : ℝ)⁻¹ ≤ 1/4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  have ht : (9:ℝ)/16 ≤ density (blocks n) := by unfold density; nlinarith
  have h := improve hn hc 877 (by linarith only [ht])
  have fin : 1757 * (size n:ℝ) ≤ 878 * (g:ℝ) := by
    linarith only [h,loss hn,Nat.cast_nonneg (α := ℝ) (size n)]
  change 1757 * size n ≤ 878 * g
  exact_mod_cast fin

theorem all1792 (hn : 1792 ≤ n) (hc : Decides n c) : 1203 * 2^n ≤ 601 * g := by
  have big : 112 ≤ n := by omega
  have hb : (16:ℝ) ≤ blocks n := by
    exact_mod_cast (show 16 ≤ blocks n from blocks_lower (b := 4) (by norm_num; exact hn))
  have hi : (blocks n : ℝ)⁻¹ ≤ 1/16 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  have ht : (225:ℝ)/256 ≤ density (blocks n) := by unfold density; nlinarith
  have h := improve big hc (15013/25) (by linarith only [ht])
  have fin : 1203 * (size n:ℝ) ≤ 601 * (g:ℝ) := by
    linarith only [h,loss big,Nat.cast_nonneg (α := ℝ) (size n)]
  change 1203 * size n ≤ 601 * g
  exact_mod_cast fin

theorem minimum601 (hn : 1792 ≤ n) : 1203 * 2^n ≤ 601 * minG n := by
  obtain ⟨d,hd⟩ := minG_spec n
  exact all1792 hn hd.1
end Finite522
#check Finite522.all112
#check Finite522.all1792
#print axioms Finite522.minimum601
