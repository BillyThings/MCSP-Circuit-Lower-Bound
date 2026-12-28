import ResidualAudit
import ReserveAudit
import MCSP613.Bound

/-! Complement semantics by induction on synchronous evaluation rounds.
The theorem at the end uses the precise original ResidualClaim type. -/
namespace UniformAudit
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n k b : ℕ} {s : Finset (Address n)} {c : Decision n k}

theorem sign_wire (t : Table n) (z : Fin k → Bool) (w : Site n k) :
    xor (read t z w) (inputSign w) = read (opposite t) z w := by
  rcases w with a|(i|u) <;> simp [MCSP613.read,inputSign,opposite]

theorem rounds (c : Decision n k) (t : Table n) (m : ℕ) :
    run (negateInputs c) t m = run c (opposite t) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i
    rw [run,run,ih]
    dsimp only [negateInputs]
    rw [sign_wire,sign_wire]

theorem reflect (c : Decision n k) (t : Table n) :
    eval (negateInputs c) t = eval c (opposite t) := by
  unfold eval
  rw [rounds]
  dsimp only [negateInputs]
  rw [← Bool.xor_assoc,sign_wire]

theorem gen_flip {t : Table n} (h : Yes n t) : Yes n (opposite t) := by
  obtain ⟨d,ord,rfl⟩ := h
  let e : Net (Fin n) n := (d.1,d.2.1,!d.2.2)
  refine ⟨e,ord,?_⟩
  funext x
  have eq (m : ℕ) : run e x m = run d x m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      funext i
      rw [run,run,ih]
  unfold opposite eval
  rw [eq]
  exact Bool.xor_not _ _

theorem invariant (t : Table n) : Yes n (opposite t) ↔ Yes n t := by
  refine ⟨fun h => ?_,gen_flip⟩
  have e : opposite (opposite t) = t := by funext x; simp [opposite]
  rw [← e]
  exact gen_flip h

def normal (bit : Bool) (c : Decision n k) := if bit then negateInputs c else c

theorem zero_model (bit : Bool) (ord : Ordered c)
    (correct : ∀ t, pins s bit t → (eval c t = true ↔ Yes n t)) :
    CorrectOn s (normal bit c) := by
  cases bit with
  | false => exact ⟨ord,correct⟩
  | true =>
    change CorrectOn s (negateInputs c)
    refine ⟨ord,?_⟩
    intro t ht
    have eq : pins s true (opposite t) := by intro x hx; simp [opposite,ht x hx]
    rw [reflect,correct _ eq,invariant]

/-- An adversary may choose the entire network after seeing s and bit. -/
theorem arbitrary (hn : 112 ≤ n) (hs : Rich s) (bit : Bool)
    (ord : Ordered c) (correct : ∀ t, pins s bit t → (eval c t = true ↔ Yes n t)) :
    2*sᶜ.card ≤ k+4 := by
  have no := NoProof.small_no hn
  exact ResidualAudit.zero (zero_model bit ord correct) (witnesses_exist hn no s hs) no

/-- The same label works simultaneously for every admissible s, both
backgrounds, all budgets and all ordered circuits. -/
theorem four_price (hn : 112 ≤ n) (hb : 1 ≤ b) (fit : 4 * (2^b)^2 ≤ n) :
    ResidualPrice n (2^b) := by
  obtain ⟨label,ok⟩ := ReserveAudit.rich_four hb fit
  refine ⟨label,?_⟩
  intro s bit safe k c ord correct
  have := arbitrary hn (ok s safe) bit ord correct
  have count := card_compl_add_card s
  rw [address_card] at count
  omega

theorem factor (hn : 112 ≤ n) : 1 ≤ Nat.log 4 (n / 7) :=
  Nat.le_log_of_pow_le (by decide) (by norm_num; omega)

theorem original_target : ResidualClaim := by
  intro n hn
  have fit := blocks_fit hn
  unfold blocks at *
  exact four_price hn (factor hn) (by omega)

theorem equality (hn : 112 ≤ n) (hs : Rich s) (bit : Bool)
    (ord : Ordered c) (correct : ∀ t, pins s bit t → (eval c t = true ↔ Yes n t))
    (eq : k+4 = 2*sᶜ.card) :
    let d := normal bit c
    Covered d s ∧ Nonempty (FirstMap d s) ∧
    ∀ D : FirstMap d s, (GroupMetric.doubles sᶜ D.dest).card = 2 ∧
    (hiddenInputs D).card = 4 ∧ d.2.1 ∈ GroupMetric.doubles sᶜ D.dest ∧
    d.2.1 ∉ branches d s ∧ (branches d s).card + 3 = sᶜ.card ∧
    (∀ j, PinLedger.hits d s j = 2) ∧ (∀ w ∈ active s k, degree d w ≤ 2) := by
  have hc := zero_model bit ord correct
  have no := NoProof.small_no hn
  have W := witnesses_exist hn no s hs
  have cov := ResidualAudit.covered_at_equality hc W no eq
  exact ⟨cov,ResidualAudit.map_of_coverage hc.1 cov,ResidualAudit.rigid hc W no eq⟩

end
end UniformAudit
#check UniformAudit.arbitrary
#check UniformAudit.equality
#check UniformAudit.original_target
#print axioms UniformAudit.original_target
