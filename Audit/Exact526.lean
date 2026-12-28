import Dag526
import Pins526
import Free526
import MCSP613.Existence

/-! Exact MCSP with an explicit threshold and all valid codes. -/
namespace Exact526
open MCSP613
noncomputable section
variable {n g w : ℕ}

/-- A single acyclic generator with arbitrary gate labels for the entire table. -/
def Small (n s : ℕ) (t : Table n) : Prop := ∃ k ≤ s, Dag526.Computes k t

theorem small_iff (n s : ℕ) (t : Table n) :
    Small n s t ↔ ∃ k ≤ s, ∃ h : Net (Fin n) k, Ordered h ∧ eval h = t := by
  simp only [Small,Dag526.iff_ordered]

theorem free_iff (n s : ℕ) (t : Table n) :
    Small n s t ↔ ∃ k, ∃ h : Net (Fin n) k, Ordered h ∧ Free526.cost h ≤ s ∧ eval h = t := by
  rw [small_iff]
  constructor
  · rintro ⟨k,hk,c,hc,he⟩
    exact ⟨k,c,hc,(Free526.cost_le c).trans hk,he⟩
  · rintro ⟨k,c,hc,hk,he⟩
    obtain ⟨d,hd,e⟩ := Free526.exact_cost c hc
    exact ⟨_,hk,d,hd,e.trans he⟩

theorem slice (n : ℕ) (t : Table n) : Small n n t ↔ Yes n t :=
  (Dag526.generator n t).symm

def encode (w s : ℕ) : Fin w → Bool := fun i => s.testBit i.val

theorem injective_code {s t : ℕ} (hs : s < 2^w) (ht : t < 2^w)
    (e : encode w s = encode w t) : s = t := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · exact congrFun e ⟨i,hi⟩
  have pow : (2:ℕ)^w ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (hs.trans_le pow),Nat.testBit_lt_two_pow (ht.trans_le pow)]

theorem code_room {s : ℕ} (hs : s ≤ 2^n) : s < 2^(n+1) :=
  hs.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))

abbrev Reader (n w g : ℕ) := Net (Address n ⊕ Fin w) g

def AtCode (c : Reader n w g) (b : Fin w → Bool) : Prop :=
  Ordered c ∧ ∀ t : Table n, eval c (Sum.elim t b) = true ↔ Small n n t

/-- Only valid encodings constrain the decision circuit. -/
def Full (n : ℕ) (c : Reader n (n+1) g) : Prop :=
  Ordered c ∧ ∀ s ≤ 2^n, ∀ t : Table n,
    eval c (Sum.elim t (encode (n+1) s)) = true ↔ Small n s t

theorem has_slice {c : Reader n (n+1) g} (h : Full n c) :
    AtCode c (encode (n+1) n) :=
  ⟨h.1,h.2 n Nat.lt_two_pow_self.le⟩

theorem restrict {c : Reader n w g} {b : Fin w → Bool} (h : AtCode c b) :
    ∃ d : Decision n g, Decides n d := by
  obtain ⟨d,hd,he⟩ := Pins526.fix c h.1 b
  refine ⟨d,hd,fun t => ?_⟩
  rw [he,h.2 t,slice]

theorem transfer {c : Reader n (n+1) g} (h : Full n c) :
    ∃ d : Decision n g, Decides n d :=
  restrict (has_slice h)

theorem paid {c : Reader n w g} {b : Fin w → Bool} (h : AtCode c b) :
    ∃ d : Decision n (Free526.cost c), Decides n d := by
  obtain ⟨d,hd,e⟩ := Free526.exact_cost c h.1
  apply restrict (c := d) (b := b)
  exact ⟨hd,by rw [e]; exact h.2⟩

theorem full_exists (n : ℕ) : ∃ g, ∃ c : Reader n (n+1) g, Full n c := by
  let Q := fun x : (Address n ⊕ Fin (n+1)) → Bool =>
    ∃ s ≤ 2^n, (fun i => x (.inr i)) = encode (n+1) s ∧
      Small n s (fun a => x (.inl a))
  obtain ⟨g,c,hc,he⟩ := Completeness.complete Q
  refine ⟨g,c,hc,?_⟩
  intro s hs t
  rw [he]
  change (∃ r ≤ 2^n, encode (n+1) s = encode (n+1) r ∧ Small n r t) ↔ Small n s t
  constructor
  · rintro ⟨r,hr,eq,hh⟩
    rwa [injective_code (code_room hs) (code_room hr) eq]
  · exact fun h => ⟨s,hs,rfl,h⟩

open scoped Classical in
def least (n : ℕ) : ℕ := Nat.find (full_exists n)

theorem least_spec (n : ℕ) :
    (∃ c : Reader n (n+1) (least n), Full n c) ∧
    ∀ {k : ℕ} (c : Reader n (n+1) k), Full n c → least n ≤ k := by
  classical
  exact ⟨Nat.find_spec (full_exists n),fun c h => Nat.find_min' (full_exists n) ⟨c,h⟩⟩

theorem compare (n : ℕ) : minG n ≤ least n := by
  obtain ⟨_,h⟩ := (least_spec n).1
  obtain ⟨d,hd⟩ := transfer h
  obtain ⟨_,hm⟩ := minG_spec n
  exact hm.2 d hd

theorem relabel {α : Type} (a : α ≃ Address n) (c : Net α g) (hc : Ordered c)
    (good : ∀ t : Table n, eval c (fun j => t (a j)) = true ↔ Small n n t) :
    ∃ d : Decision n g, Decides n d := by
  obtain ⟨d,hd,e⟩ := Pins526.rename c hc (fun i => Sum.inl (a i))
  refine ⟨d,hd,?_⟩
  intro t
  rw [e]
  exact (good t).trans (slice n t)

end
end Exact526
#check Exact526.transfer
#print axioms Exact526.compare
