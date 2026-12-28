import Length526
import Endpoint526
import Finite525

/-! Two statements in pure acyclic gate semantics, with no minimisation
or structural premise in the hypotheses. -/
namespace Final526
noncomputable section
open MCSP613 Exact526 Dag526
variable {n g : ℕ}

theorem fixed (ε : ℝ) (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ g (f : Table n → Bool), Computes g f →
      (∀ t, f t = true ↔ ∃ k ≤ n, Computes k t) →
      (2+1/316-ε) * (2:ℝ)^n < g := by
  obtain ⟨N,h⟩ := Length526.fixed_uniform ε he
  refine ⟨N,?_⟩
  intro n hn g f hcomp good
  obtain ⟨c,hc,rfl⟩ := (iff_ordered g f).mp hcomp
  have hd : Decides n c := ⟨hc,fun t => (good t).trans (generator n t).symm⟩
  exact (h n hn c hd).trans_le (Nat.cast_le.mpr (Free526.cost_le _))

theorem full (ε : ℝ) (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ g (f : ((Address n ⊕ Fin (n+1)) → Bool) → Bool),
      Computes g f →
      (∀ s ≤ 2^n, ∀ t : Table n,
        f (Sum.elim t (encode (n+1) s)) = true ↔ ∃ k ≤ s, Computes k t) →
      (2+1/316-ε) * ((2:ℝ)^n + ↑(n+1 : ℕ)) < g := by
  obtain ⟨N,h⟩ := Length526.full_uniform ε he
  refine ⟨N,?_⟩
  intro n hn g f hcomp good
  obtain ⟨c,hc,rfl⟩ := (iff_ordered g f).mp hcomp
  have hd : Full n c := ⟨hc,good⟩
  exact (h n hn c hd).trans_le (Nat.cast_le.mpr (Free526.cost_le _))

theorem realised (n : ℕ) :
    ∃ f : ((Address n ⊕ Fin (n+1)) → Bool) → Bool, Computes (least n) f ∧
      ∀ s ≤ 2^n, ∀ t : Table n,
        f (Sum.elim t (encode (n+1) s)) = true ↔ ∃ k ≤ s, Computes k t := by
  obtain ⟨c,hc⟩ := (least_spec n).1
  exact ⟨eval c,(iff_ordered _ _).mpr ⟨c,hc.1,rfl⟩,hc.2⟩

/-- The wrong quantifier order, choosing a fresh circuit at each address,
would admit every table, even at budget zero. -/
theorem pointwise (t : Table n) (a : Address n) :
    ∃ c : Net (Fin n) 0, Ordered c ∧ eval c a = t a :=
  ⟨(Fin.elim0,.inr (.inr ()),t a),fun i => Fin.elim0 i,
    by change xor false (t a) = t a; cases t a <;> rfl⟩

/-- Verify nontriviality without using the circuit lower bound. -/
theorem rejects (hn : 32 ≤ n) : ∃ t : Table n, ¬Small n n t := by
  classical
  by_contra! h
  have all : ∀ t, Yes n t := fun t => (slice _ _).mp (h t)
  have cap := yes_bound n
  have card : Fintype.card (Table n) = 2 ^ size n := by
    change Fintype.card (Address n → Bool) = _
    rw [Fintype.card_fun,Fintype.card_bool,address_card]
  rw [Finset.filter_true_of_mem (fun t _ => all t),Finset.card_univ,card] at cap
  have hi : desc n < size n := by
    have he := exponential_margin hn
    have hd := desc_bound (by omega : 2 ≤ n)
    nlinarith
  exact (not_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) hi)) cap

theorem accepts (n : ℕ) (b : Bool) : Small n n (fun _ => b) :=
  (slice n _).mpr (constant_yes n b)

/-- An explicit coefficient just below the limiting one. -/
theorem finite317 (hn : 1835008 ≤ n) {c : Decision n g} (hc : Decides n c) :
    635 * 2^n ≤ 317 * g := by
  have big : 112 ≤ n := by omega
  have hb : (512:ℝ) ≤ blocks n := by
    exact_mod_cast (show 512 ≤ blocks n from blocks_lower (b := 9) (by norm_num; exact hn))
  have hi : (blocks n : ℝ)⁻¹ ≤ 1/512 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  have ht : (261121:ℝ)/262144 ≤ density (blocks n) := by unfold density; nlinarith
  have h := Finite525.improve big hc (31699/100) (by linarith only [ht])
  have fin : 635 * (size n:ℝ) ≤ 317 * (g:ℝ) := by
    linarith only [h,Finite525.loss big,Nat.cast_nonneg (α := ℝ) (size n)]
  change 635 * size n ≤ 317 * g
  exact_mod_cast fin

theorem full317 (hn : 1835008 ≤ n) {c : Reader n (n+1) g} (hc : Full n c) :
    635 * 2^n ≤ 317 * Free526.cost c := by
  obtain ⟨_,hd⟩ := paid (has_slice hc)
  exact finite317 hn hd

theorem toy317 (hn : 1835008 ≤ n) : 635 * 2^n ≤ 317 * Endpoint526.toy n := by
  have hb : 100000 * n^2 ≤ 2^n := exponential_margin (by omega)
  have large : (200000:ℝ) ≤ 2^n := by
    exact_mod_cast (show 200000 ≤ 2^n by nlinarith)
  have h : 635 * (2:ℝ)^n ≤ 317 * (Endpoint526.toy n : ℝ) := by
    linarith only [(Endpoint526.range n).1,large]
  exact_mod_cast h

end
end Final526
#check Final526.fixed
#check Final526.full
#check Final526.full317
#print axioms Final526.fixed
#print axioms Final526.full
#print axioms Final526.full317
