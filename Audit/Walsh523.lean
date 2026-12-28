import MCSP613.Affine

/-! An exact decomposition of the supplier bound. The mask transform is
derived by multiplying the two-point sums on each input coordinate. -/
namespace Walsh523
noncomputable section
open Finset MCSP613
open scoped Classical
variable {n : ℕ}

def chi (x a : Address n) : ℝ := ∏ i, signBit (a i && x i)

def coeff (f : Address n → ℝ) (x : Address n) := avg fun a => f a * chi x a

def zeroMask (n : ℕ) : Address n := fun _ => false

theorem zero_coeff (f : Address n → ℝ) : coeff f (zeroMask n) = avg f := by
  simp [coeff,chi,zeroMask,signBit]

theorem kernel (a b : Address n) :
    (∑ x, chi x a * chi x b) = if a = b then (Fintype.card (Address n) : ℝ) else 0 := by
  let row := fun i (z : Bool) => signBit (a i && z) * signBit (b i && z)
  have key : (∑ x, chi x a * chi x b) = ∏ i, ∑ z, row i z := by
    rw [Fintype.prod_sum (κ := fun _ => Bool) row]
    simp only [row,chi,prod_mul_distrib]
  rw [key]
  by_cases h : a = b
  · rw [if_pos h]
    have each (i) : ∑ z, row i z = (2:ℝ) := by
      rw [Fintype.sum_bool]
      dsimp only [row]
      rw [h,← sq,← sq,sign_sq,sign_sq]
      norm_num
    simp_rw [each]
    simp [address_card,size]
  · rw [if_neg h]
    have ex : ∃ i, a i ≠ b i := by
      by_contra hh
      exact h (funext fun i => Classical.byContradiction fun hne => hh ⟨i,hne⟩)
    obtain ⟨i,hi⟩ := ex
    apply prod_eq_zero (mem_univ i)
    rw [Fintype.sum_bool]
    dsimp only [row]
    revert hi
    cases a i <;> cases b i <;> norm_num [signBit]

theorem inversion (f : Address n → ℝ) (b : Address n) :
    (∑ x, coeff f x * chi x b) = f b := by
  have part (x) : coeff f x * chi x b =
      avg (fun a => f a * (chi x a * chi x b)) := by
    rw [mul_comm,coeff,← avg_mul]
    congr 1
    funext a
    ring
  simp_rw [part]
  rw [← avg_sum univ (fun x a => f a * (chi x a * chi x b))]
  simp_rw [← mul_sum, kernel]
  have nz : (Fintype.card (Address n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg,mul_ite,nz]

theorem parseval (f : Address n → ℝ) :
    (∑ x, (coeff f x)^2) = avg (fun a => (f a)^2) := by
  have part (x) : (coeff f x)^2 = avg (fun a => f a * (coeff f x * chi x a)) := by
    rw [sq]
    conv_lhs => rhs; unfold coeff
    rw [← avg_mul]
    congr 1
    funext a
    ring
  simp_rw [part]
  rw [← avg_sum univ (fun x a => f a * (coeff f x * chi x a))]
  simp_rw [← mul_sum,inversion,sq]

def evenPart (h : Sample n → Bool) (a : Address n) : ℝ :=
  (signBit (h (a,false)) + signBit (h (a,true))) / 2

def oddPart (h : Sample n → Bool) (a : Address n) : ℝ :=
  (signBit (h (a,false)) - signBit (h (a,true))) / 2

theorem split (F : Sample n → ℝ) :
    avg F = avg (fun a : Address n => (F (a,false) + F (a,true))/2) := by
  unfold avg
  rw [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  simp only [Fintype.sum_bool,div_eq_mul_inv,← sum_mul,sum_add_distrib]
  ring

theorem mean (h : Sample n → Bool) :
    avg (fun w => signBit (h w)) = coeff (evenPart h) (zeroMask n) := by
  rw [zero_coeff,split]
  rfl

theorem corr (h : Sample n → Bool) (x : Address n) :
    avg (fun w => signBit (xor (probe w x) (h w))) = coeff (oddPart h) x := by
  rw [split,coeff]
  congr 1
  funext a
  simp only [sign_xor,probe_sign,oddPart,chi]
  change (_ * (1:ℝ) * _ + _ * (-1:ℝ) * _) / 2 = _
  ring

theorem energy (h : Sample n → Bool) :
    (∑ x, (coeff (evenPart h) x)^2) + (∑ x, (coeff (oddPart h) x)^2) = 1 := by
  rw [parseval,parseval,← avg_add]
  have norm (a : Address n) : (evenPart h a)^2 + (oddPart h a)^2 = 1 := by
    unfold evenPart oddPart
    cases h (a,false) <;> cases h (a,true) <;> norm_num [signBit]
  simp_rw [norm,avg_const]

theorem credit (h : Sample n → Bool) (x : Address n) :
    1/2 - variation (fun w => xor (probe w x) (h w)) = (coeff (oddPart h) x)^2 / 2 := by
  unfold variation
  rw [corr]
  ring

def missing (s : Finset (Address n)) (h : Sample n → Bool) : ℝ :=
  (∑ x ∈ sᶜ, (coeff (oddPart h) x)^2) / 2

def evenLoss (h : Sample n → Bool) : ℝ :=
  (∑ x ∈ univ.erase (zeroMask n), (coeff (evenPart h) x)^2) / 2

def sensitivity (h : Sample n → Bool) : ℝ :=
  avg (fun a : Address n => if h (a,false) = h (a,true) then (0:ℝ) else 1)

theorem sensitivity_eq (h : Sample n → Bool) :
    sensitivity h = ∑ x, (coeff (oddPart h) x)^2 := by
  rw [parseval]
  unfold sensitivity
  congr 1
  funext a
  unfold oddPart
  cases h (a,false) <;> cases h (a,true) <;> norm_num [signBit]

theorem offset (s : Finset (Address n)) (h : Sample n → Bool) :
    (∑ x ∈ s, (1/2 - variation (fun w => xor (probe w x) (h w)))) +
      missing s h = sensitivity h / 2 := by
  simp_rw [credit]
  rw [missing,sensitivity_eq]
  simp only [div_eq_mul_inv,← sum_mul,← add_mul,sum_add_sum_compl]

theorem variation_split (h : Sample n → Bool) :
    sensitivity h / 2 + evenLoss h = variation h := by
  have e := sum_erase_add univ (fun x => (coeff (evenPart h) x)^2) (mem_univ (zeroMask n))
  rw [sensitivity_eq,evenLoss,variation,mean]
  have tot := energy h
  rw [← e] at tot
  dsimp only at tot
  linarith only [tot]

theorem slack (s : Finset (Address n)) (h : Sample n → Bool) :
    (∑ x ∈ s, (1/2 - variation (fun w => xor (probe w x) (h w)))) +
      missing s h + evenLoss h = variation h := by
  rw [offset,variation_split]

theorem sharp_bound (s : Finset (Address n)) (h : Sample n → Bool) :
    (∑ x ∈ s, (1/2 - variation (fun w => xor (probe w x) (h w)))) ≤ sensitivity h / 2 ∧
      sensitivity h / 2 ≤ variation h := by
  have a : 0 ≤ missing s h := by unfold missing; positivity
  have b : 0 ≤ evenLoss h := by unfold evenLoss; positivity
  exact ⟨by linarith only [a,offset s h],by linarith only [b,variation_split h]⟩

theorem affine_saving (s : Finset (Address n)) (h : Sample n → Bool) :
    (∑ x ∈ s, (1/2 - variation (fun w => xor (probe w x) (h w)))) ≤ variation h :=
  (sharp_bound s h).1.trans (sharp_bound s h).2

theorem probe_centred (x : Address n) :
    avg (fun s : Sample n => signBit (probe s x)) = 0 := by
  rw [split]
  have zero (a : Address n) : (signBit (probe (a,false) x) +
      signBit (probe (a,true) x)) / 2 = 0 := by
    rw [probe_sign,probe_sign]
    change (_ * (1:ℝ) + _ * (-1:ℝ)) / 2 = 0
    ring
  simp_rw [zero,avg_const]

theorem chi_comm (x a : Address n) : chi x a = chi a x := by
  unfold chi
  exact prod_congr rfl (fun _ _ => by rw [Bool.and_comm])

theorem probe_orth (x y : Address n) :
    avg (fun s : Sample n => signBit (probe s x) * signBit (probe s y)) =
    if x = y then 1 else 0 := by
  rw [split]
  have col (a : Address n) :
      (signBit (probe (a,false) x) * signBit (probe (a,false) y) +
       signBit (probe (a,true) x) * signBit (probe (a,true) y)) / 2 =
      chi a x * chi a y := by
    rw [chi_comm a x,chi_comm a y]
    simp only [probe_sign]
    change (chi x a * 1 * (chi y a * 1) + (chi x a * (-1)) * (chi y a * (-1))) / 2 = _
    ring
  simp_rw [col]
  rw [avg,kernel]
  have nz : (Fintype.card (Address n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  split <;> simp [nz]

theorem pair_variation (x y : Address n) (h : x ≠ y) :
    variation (fun s => xor (probe s x) (probe s y)) = 1/2 := by
  simp [variation, Walsh523.probe_orth, h]

theorem raw_variation (x : Address n) :
    variation (fun s => probe s x) = 1/2 := by
  simp [variation, Walsh523.probe_centred]

theorem evenLoss_zero (h : Sample n → Bool) :
    evenLoss h = 0 ↔ ∀ a b, evenPart h a = evenPart h b := by
  constructor
  · intro hz
    have zero : ∀ x ∈ univ.erase (zeroMask n), coeff (evenPart h) x ^ 2 = 0 := by
      apply (sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (coeff (evenPart h) x))).mp
      unfold evenLoss at hz
      linarith
    have eq (a) : evenPart h a = coeff (evenPart h) (zeroMask n) := by
      rw [← inversion (evenPart h) a]
      rw [sum_eq_single (zeroMask n)]
      · simp [chi,zeroMask,signBit]
      · intro b hb bne
        have hzero := zero b (mem_erase.mpr ⟨bne,hb⟩)
        rw [show coeff (evenPart h) b = 0 by nlinarith,zero_mul]
      · simp
    exact fun a b => (eq a).trans (eq b).symm
  · intro hconst
    let e := evenPart h (zeroMask n)
    have eq : evenPart h = fun _ => e := funext fun a => hconst a _
    have splitE := sum_erase_add univ (fun x => (coeff (evenPart h) x)^2)
      (mem_univ (zeroMask n))
    rw [parseval] at splitE
    dsimp only at splitE
    rw [zero_coeff,eq,avg_const,avg_const] at splitE
    unfold evenLoss
    rw [eq]
    linarith only [splitE]

theorem missing_zero (s : Finset (Address n)) (h : Sample n → Bool) :
    missing s h = 0 ↔ ∀ x ∉ s, coeff (oddPart h) x = 0 := by
  have z : missing s h = 0 ↔ (∑ x ∈ sᶜ, coeff (oddPart h) x ^ 2) = 0 := by
    unfold missing
    constructor <;> intro hz <;> linarith
  rw [z,sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

theorem equality (s : Finset (Address n)) (h : Sample n → Bool) :
    (∑ x ∈ s, (1/2 - variation (fun w => xor (probe w x) (h w)))) = variation h ↔
      (∀ x ∉ s, coeff (oddPart h) x = 0) ∧ (∀ a b, evenPart h a = evenPart h b) := by
  rw [← missing_zero,← evenLoss_zero]
  have a : 0 ≤ missing s h := by unfold missing; positivity
  have b : 0 ≤ evenLoss h := by unfold evenLoss; positivity
  have eq := slack s h
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨u,v⟩
    linarith only [eq,u,v]

/-- Equality on the full set leaves exactly the constant and the always
offset-sensitive suppliers. For a subset the missing coefficients must
also vanish. -/
theorem all_equality (h : Sample n → Bool) :
    (∑ x : Address n, (1/2 - variation (fun w => xor (probe w x) (h w)))) = variation h ↔
      (∃ b, ∀ w, h w = b) ∨ (∀ a, h (a,false) ≠ h (a,true)) := by
  rw [equality]
  simp only [mem_univ,not_true_eq_false,IsEmpty.forall_iff,implies_true,true_and]
  constructor
  · intro hc
    by_cases diff : ∀ a, h (a,false) ≠ h (a,true)
    · exact Or.inr diff
    push_neg at diff
    obtain ⟨a,ha⟩ := diff
    left
    refine ⟨h (a,true),?_⟩
    rintro ⟨c,b⟩
    have e := hc a c
    unfold evenPart at e
    rw [ha] at e
    cases b <;> cases ht : h (a,true) <;> cases hf : h (c,false) <;>
      cases hg : h (c,true) <;> norm_num [ht,hf,hg,signBit] at e ⊢
  · rintro (⟨v,hv⟩ | hdiff)
    · intro x y
      simp [evenPart,hv]
    · have hz (x) : evenPart h x = 0 := by
        rw [evenPart,Bool.eq_not_of_ne (hdiff x)]
        cases h (x,true) <;> norm_num [signBit]
      exact fun x y => (hz x).trans (hz y).symm

end
end Walsh523
#check Walsh523.sharp_bound
#check Walsh523.slack
#check Walsh523.all_equality
#print axioms Walsh523.affine_saving
#print axioms Walsh523.equality
#print axioms Walsh523.all_equality
#print axioms Walsh523.probe_orth
