import MCSP613.Closed
import MCSP613.Existence

/-!
# The exact MCSP lower bound at generator budget n

The two former assumptions are proved in Closed. Existence constructs
decision circuits at every length. Here the statements refer directly
to the minimum gate count, without premises about a chosen family.
-/
namespace MCSP613
open Filter

theorem minimum_liminf :
    ENNReal.ofReal (2 + 1/613) ≤
      liminf (fun n => ENNReal.ofReal ((minG n : ℝ) / 2^n)) atTop :=
  family_liminf minG (fun n => by
    obtain ⟨c,hc⟩ := minG_spec n
    exact ⟨c,hc.1⟩)

theorem minimum_eventually (r : ℝ) (hr : r < 2 + 1/613) :
    ∀ᶠ n in atTop, r * 2^n < (minG n : ℝ) := by
  filter_upwards [mcsp613 r hr] with n h
  obtain ⟨c,hc⟩ := minG_spec n
  exact (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp (h hc.1)

theorem minimum700 {n : ℕ} (hn : 4096 ≤ n) :
    1401 * 2^n ≤ 700 * minG n := by
  obtain ⟨c,hc⟩ := minG_spec n
  exact mcsp700 hn hc.1

end MCSP613
