import Shift522
import Incidence522
import Checked521

/-! Joint selection and the revised direct input bound. -/
namespace Select522
noncomputable section
open Finset MCSP613
open scoped Classical
variable {n g Q : ℕ} {c : Decision n g}

theorem choose_set {α β : Type} [DecidableEq α] [DecidableEq β] {m : ℕ}
    (hm : 0 < m) (hq : 0 < Q) (s : Finset α) (a : α → Finset β)
    (h : ∀ u ⊆ s, u.Nonempty → ∃ i ∈ u,
      (u.filter (fun j => j = i ∨ ¬ Disjoint (a i) (a j))).card ≤ m)
    (b : α → Bool) (label : α → Fin Q × Fin Q) :
    ∃ t ⊆ s, Separate t a ∧ (∃ v, ∀ x ∈ t, b x = v) ∧
      (∃ y, ∀ x ∈ t, outside (label x) y) ∧
      (Q-1)^2 * s.card ≤ (2*m) * Q^2 * t.card ∧
      density Q * s.card ≤ ((2*m : ℕ):ℝ) * t.card := by
  obtain ⟨t,ht,sep,hb,hy,k⟩ := Shift522.weighted hm hq s a h b label (fun _ => 1)
  have exactCount : (Q-1)^2 * s.card ≤ (2*m) * Q^2 * t.card := by simpa using k
  exact ⟨t,ht,sep,hb,hy,exactCount,Shift522.fraction hq exactCount⟩

theorem direct_bound {d : Finset (Address n)} (hq : 2 ≤ Q) (D : Deletions g Q d) :
    0 ≤ (g:ℝ) - 2 * size n + 4 ∧
    density Q * ((d.card:ℝ) - 16 - 2 * (g - 2 * (size n:ℝ) + 4)) ≤
      14 * (g - 2 * (size n:ℝ) + 4) := by
  obtain ⟨s,hs,sep,b,y,_,lo⟩ := choose_set (m := 7) (by decide) (by omega : 0 < Q)
    D.eligible D.triple D.local_bound D.force D.label
  obtain ⟨r,h,h'⟩ := D.residual s hs sep b y
  have e : (s.card:ℝ) + 2 * size n ≤ g + (4:ℝ) := by
    exact_mod_cast (show s.card + 2 * size n ≤ g + 4 by omega)
  have inc := mul_le_mul_of_nonneg_left (show
      (d.card:ℝ) - 16 - 2 * (g - 2 * (size n:ℝ) + 4) ≤ D.eligible.card by
        linarith [D.exceptions]) (density_range hq).1.le
  norm_num at lo
  constructor
  · linarith [(Nat.cast_nonneg (α := ℝ) s.card)]
  · linarith only [inc,e,lo]

theorem select12 (hc : Ordered c) (D : Candidates c) (hq : 0 < Q)
    (label : Address n → Fin Q × Fin Q) :
    ∃ s ⊆ D.pool, Separate s D.triple ∧ (∃ b, ∀ x ∈ s, D.bit x = b) ∧
      (∃ y, ∀ x ∈ s, outside (label x) y) ∧
      (Q-1)^2 * D.pool.card ≤ 12 * Q^2 * s.card ∧ density Q * D.pool.card ≤ 12 * (s.card:ℝ) := by
  simpa using choose_set (m := 6) (by decide) hq D.pool D.triple (Incidence522.six hc D) D.bit label

theorem direct12 (hn : 112 ≤ n) (hc : Optimal n c) :
    0 ≤ (g:ℝ) - 2 * size n + 4 ∧
    density (blocks n) * ((p c:ℝ) - 2 * (g - 2 * (size n:ℝ) + 4)) ≤
      12 * (g - 2 * (size n:ℝ) + 4) := by
  obtain ⟨D,_,hp,label,limit⟩ := Checked521.integrated hn hc
  have hq := blocks_ge hn
  obtain ⟨s,hs,sep,⟨b,hb⟩,y,_,lo⟩ := select12 hc.1.1 D (by omega) label
  have e : (s.card:ℝ) + 2 * size n ≤ g + (4:ℝ) := by
    exact_mod_cast (limit s hs b hb y).2 sep
  have inc := mul_le_mul_of_nonneg_left (show
      (p c:ℝ) - 2 * (g - 2 * (size n:ℝ) + 4) ≤ D.pool.card by
        linarith only [hp]) (density_range hq).1.le
  constructor
  · linarith [(Nat.cast_nonneg (α := ℝ) s.card)]
  · linarith only [inc,e,lo]

end
end Select522
#check Select522.select12
#check Select522.direct12
#print axioms Select522.direct_bound
#print axioms Select522.direct12
