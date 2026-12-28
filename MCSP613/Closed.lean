import MCSP613.Frontier
import MCSP613.Visibility
import MCSP613.SmallNo

/-! The two first-destination theorems and their unrestricted consequences.
All statements below are in the original exact MCSP model. -/
namespace MCSP613
noncomputable section
open Filter Topology
variable {n g : ℕ} {c : Decision n g}

theorem branchClaim : BranchClaim :=
  branch_of_small (fun _ hn => NoProof.small_no hn)

theorem visibilityClaim : VisibilityClaim :=
  visible_of_small (fun _ hn => NoProof.small_no hn)

theorem residualPrice : ResidualClaim := price_from_branches branchClaim

theorem exceptionBudget : ExceptionClaim := budget_from_branches branchClaim visibilityClaim

theorem mcsp_finite (hn : 112 ≤ n) (hc : Decides n c) :
    let t := density (blocks n)
    2 * (size n:ℝ) - 4 + max 0
      (((size n:ℝ) - 81 * desc n - 467) / (109 + 504/t)) ≤ g :=
  mcsp_finite_of_branches branchClaim visibilityClaim hn hc

theorem mcsp700 (hn : 4096 ≤ n) (hc : Decides n c) : 1401 * 2^n ≤ 700 * g :=
  mcsp700_of_branches branchClaim visibilityClaim hn hc

theorem mcsp613 : Target613 :=
  mcsp613_of_branches branchClaim visibilityClaim

theorem mcsp613_eventually (r : ℝ) (hr : r < 2 + 1/613) :
    ∀ᶠ m in atTop, ∀ {k : ℕ} {d : Decision m k}, Decides m d → r < (k:ℝ) / 2^m :=
  mcsp613 r hr

theorem family_liminf (G : ℕ → ℕ)
    (family : ∀ m, ∃ d : Decision m (G m), Decides m d) :
    ENNReal.ofReal (2 + 1/613) ≤
      liminf (fun m => ENNReal.ofReal ((G m : ℝ) / 2^m)) atTop :=
  mcsp613_liminf branchClaim visibilityClaim G family

end
end MCSP613
