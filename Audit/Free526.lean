import Layout523

/-! Only operations depending on both formal operands are charged.
Every other slot can be replaced by an earlier wire with a fixed sign.
The replacements compose along arbitrary chains and affect all uses. -/
namespace Free526
noncomputable section
open MCSP613 Finset Layout523
open scoped Classical
variable {α : Type} {g : ℕ}

def genuine (op : Op) : Prop :=
  (∃ b, op false b ≠ op true b) ∧ (∃ b, op b false ≠ op b true)

def active (c : Net α g) := univ.filter (fun i => genuine (c.1 i).2.2)

def cost (c : Net α g) := (active c).card

theorem cost_le (c : Net α g) : cost c ≤ g := by
  simpa only [card_univ,Fintype.card_fin] using card_le_card (subset_univ (active c))

theorem unary (op : Op) (h : ¬ genuine op) :
    (∃ f : Bool → Bool, ∀ a b, op a b = f a) ∨
    (∃ f : Bool → Bool, ∀ a b, op a b = f b) := by
  by_cases ha : ∃ b, op false b ≠ op true b
  · have hb : ¬ ∃ b, op b false ≠ op b true := fun e => h ⟨ha,e⟩
    push_neg at hb
    refine Or.inl ⟨fun a => op a false, fun a b => ?_⟩
    cases b
    · rfl
    · exact (hb a).symm
  · push_neg at ha
    refine Or.inr ⟨op false, fun a b => ?_⟩
    cases a
    · rfl
    · exact (ha b).symm

theorem earlier (c : Net α g) (hc : Ordered c) (i : Fin g) (hi : i ∉ active c) :
    ∃ u : Wire α g, available i.val u ∧
      ∃ b : Bool, ∀ x, run c x g i = xor (read x (run c x g) u) b := by
  have non : ¬ genuine (c.1 i).2.2 := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hu : ∃ v : Wire α g, available i.val v ∧
      ∃ f : Bool → Bool, ∀ x, run c x g i = f (read x (run c x g) v) := by
    rcases unary _ non with ⟨f,hf⟩|⟨f,hf⟩
    · refine ⟨_,(hc i).1,f,fun x => ?_⟩
      rw [gate_eval hc x i,hf]
    · refine ⟨_,(hc i).2,f,fun x => ?_⟩
      rw [gate_eval hc x i,hf]
  obtain ⟨v,hv,f,he⟩ := hu
  by_cases same : f false = f true
  · refine ⟨zeroWire,trivial,f false,fun x => ?_⟩
    rw [he x]
    cases read x (run c x g) v <;> simp [zeroWire,MCSP613.read,same]
  · refine ⟨v,hv,f false,fun x => ?_⟩
    rw [he x]
    cases read x (run c x g) v <;> simp [Bool.eq_not_of_ne (Ne.symm same)]

theorem later {v : Wire α g} {i j : ℕ} (h : available i v) (le : i ≤ j) :
    available j v := by
  rcases v with _|(k|_)
  · trivial
  · exact lt_of_lt_of_le (show k.val < i from h) le
  · trivial

theorem represent (c : Net α g) (hc : Ordered c) (v : Wire α g) :
    ∃ t, Represents c (active c) v t := by
  have aux (k : ℕ) (w : Wire α g) (hw : available k w) :
      ∃ t, Represents c (active c) w t := by
    induction k generalizing w with
    | zero =>
      apply retained
      rintro i rfl
      exact (Nat.not_lt_zero i.val hw).elim
    | succ k ih =>
      rcases w with a|(i|u)
      · exact retained _ _ (fun _ h => by cases h)
      · by_cases hi : i ∈ active c
        · apply retained
          intro j e
          have eq : i = j := Sum.inl.inj (Sum.inr.inj e)
          exact eq ▸ hi
        obtain ⟨u,hu,b,eq⟩ := earlier c hc i hi
        obtain ⟨t,ht,et⟩ := ih u (later hu (Nat.le_of_lt_succ hw))
        refine ⟨(t.1,xor t.2 b),fun j hj => ht j (later hu ?_),fun x => ?_⟩
        · exact le_of_lt (show i.val < ((enum (active c)) j).val.val from hj)
        · change run c x g i = _
          rw [eq x,et x,Bool.xor_assoc]
      · exact retained _ _ (fun _ h => by cases h)
  apply aux g v
  rcases v with _|(i|_)
  · trivial
  · exact i.isLt
  · trivial

theorem exact_cost (c : Net α g) (hc : Ordered c) :
    ∃ d : Net α (cost c), Ordered d ∧ eval d = eval c := by
  obtain ⟨d,hd,he,_⟩ := rebuild hc (active c) (represent c hc)
  exact ⟨d,hd,he⟩

theorem compress (c : Net α g) (hc : Ordered c) :
    ∃ k ≤ cost c, ∃ d : Net α k, Ordered d ∧ eval d = eval c :=
  ⟨cost c,le_rfl,exact_cost c hc⟩

end
end Free526
#check Free526.cost_le
#check Free526.compress
#print axioms Free526.compress
