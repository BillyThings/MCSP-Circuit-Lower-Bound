import MCSP613.Sparse

/-!
A normalisation theorem with an explicit reindexing of all remaining
gates. It applies without any bound on fan-out. A sign on a substituted
wire is absorbed into each consuming truth table and the final sign.
-/
namespace MCSP613
noncomputable section
open scoped Classical
variable {α : Type} {k g n : ℕ}

def Redundant (c : Net α g) (i : Fin g) : Prop :=
  ∃ w : Wire α g, available i.val w ∧ ∃ b : Bool,
    ∀ x, run c x g i = xor (read x (run c x g) w) b

private def projected (c : Net α (k+1)) (i : Fin (k+1)) (x : α → Bool) :=
  fun j : Fin k => run c x (k+1) (i.succAbove j)

private def Target (c : Net α (k+1)) (i : Fin (k+1)) (w : Wire α (k+1))
    (r : Wire α k × Bool) :=
  (∀ j : Fin k, available (i.succAbove j).val w → available j.val r.1) ∧
  ∀ x, read x (run c x (k+1)) w = xor (read x (projected c i x) r.1) r.2

private theorem keepWire (c : Net α (k+1)) (i : Fin (k+1)) (w : Wire α (k+1))
    (h : w ≠ .inr (.inl i)) : ∃ r, Target c i w r := by
  rcases w with a | (j | ⟨⟩)
  · exact ⟨(.inl a,false), fun _ _ => trivial,fun _ => (Bool.xor_false _).symm⟩
  · have ne : j ≠ i := by intro he; exact h (by rw [he])
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ne
    refine ⟨(.inr (.inl j),false),?_,fun _ => (Bool.xor_false _).symm⟩
    exact fun _ hlt => Fin.succAbove_lt_succAbove_iff.mp hlt
  · exact ⟨(.inr (.inr ()),false), fun _ _ => trivial,fun _ => rfl⟩

private theorem redirectWire (c : Net α (k+1)) (i : Fin (k+1)) (hi : Redundant c i)
    (w : Wire α (k+1)) : ∃ r, Target c i w r := by
  by_cases eq : w = .inr (.inl i)
  · subst w
    obtain ⟨v,hv,b,hb⟩ := hi
    have ne : v ≠ .inr (.inl i) := by
      intro e; rw [e] at hv; exact lt_irrefl _ hv
    obtain ⟨r,ha,he⟩ := keepWire c i v ne
    refine ⟨(r.1,xor r.2 b),?_,?_⟩
    · intro j hj
      apply ha
      rcases v with _ | (z | _)
      · trivial
      · exact lt_trans (show z.val < i.val from hv) hj
      · trivial
    · intro x
      change run c x (k+1) i = _
      rw [hb,he,Bool.xor_assoc]
  exact keepWire c i w eq

theorem eliminate {c : Net α (k+1)} (hc : Ordered c)
    (i : Fin (k+1)) (hi : Redundant c i) :
    ∃ d : Net α k, Ordered d ∧ eval d = eval c := by
  choose r hr using redirectWire c i hi
  let lift := fun (gate : Gate α (k+1)) =>
    ((r gate.1).1, (r gate.2.1).1,
      fun a b => gate.2.2 (xor a (r gate.1).2) (xor b (r gate.2.1).2))
  let d : Net α k := (fun j => lift (c.1 (i.succAbove j)),
    (r c.2.1).1,xor (r c.2.1).2 c.2.2)
  have hd : Ordered d := fun j =>
    ⟨(hr _).1 j (hc (i.succAbove j)).1, (hr _).1 j (hc (i.succAbove j)).2⟩
  refine ⟨d,hd,?_⟩
  funext x
  have runeq : run d x k = projected c i x := by
    apply fixed_run hd
    intro j
    change run c x (k+1) (i.succAbove j) = _
    conv_lhs =>
      rw [gate_eval hc, (hr _).2 x, (hr _).2 x]
  unfold eval
  rw [runeq, (hr c.2.1).2 x, Bool.xor_assoc]

theorem no_redundancy {c : Decision n g} (hc : Optimal n c) (i : Fin g) :
    ¬ Redundant c i := by
  intro h
  cases g with
  | zero => exact Fin.elim0 i
  | succ k =>
    obtain ⟨d,hd,he⟩ := eliminate hc.1.1 i h
    have hle := hc.2 d ⟨hd,by rw [he]; exact hc.1.2⟩
    omega

theorem no_duplicates {c : Decision n g} (hc : Optimal n c)
    (i j : Fin g) (b : Bool) (h : ∀ x, run c x g i = xor (run c x g j) b) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exfalso
    apply no_redundancy hc j
    refine ⟨.inr (.inl i),lt,b,?_⟩
    intro x
    change run c x g j = xor (run c x g i) b
    rw [h x,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  · exact eq
  · exact (no_redundancy hc i ⟨.inr (.inl j),gt,b,h⟩).elim

private theorem xor_pins {c : Decision n g} (hc : Optimal n c)
    (i : Fin g) (hi : i ∈ rawXor c) :
    ∃ a w, (((c.1 i).1,(c.1 i).2.1) = partner a w ∨
      ((c.1 i).2.1,(c.1 i).1) = partner a w) ∧ w ≠ .inl a := by
  obtain ⟨hi',a,ha⟩ := Finset.mem_filter.mp hi
  obtain ⟨b,hb⟩ := (Finset.mem_filter.mp (show i ∈ allXor c from hi')).2
  have fixed (x : Table n) :
      run c x g i = xor (xor (read x (run c x g) (c.1 i).1)
        (read x (run c x g) (c.1 i).2.1)) b := by rw [gate_eval hc.1.1,hb]
  have ne : (c.1 i).1 ≠ (c.1 i).2.1 := by
    intro h
    apply no_redundancy hc i
    refine ⟨.inr (.inr ()),trivial,b,fun x => ?_⟩
    rw [fixed,h,Bool.xor_self]; rfl
  rcases ha with ha|ha
  · rcases hw : (c.1 i).2.1 with z | (j | u)
    · refine ⟨a,.inl z, Or.inl (by rw [ha]; rfl),?_⟩
      intro h; cases h; exact ne (ha.trans hw.symm)
    · exact ⟨a,.inr j, Or.inl (by rw [ha]; rfl), by simp⟩
    · exfalso
      apply no_redundancy hc i
      refine ⟨(c.1 i).1,(hc.1.1 i).1,b,fun x => ?_⟩
      rw [fixed,hw]; simp [read]
  · rcases hw : (c.1 i).1 with z | (j | u)
    · refine ⟨a,.inl z, Or.inr (by rw [ha]; rfl),?_⟩
      intro h; cases h; exact ne (hw.trans ha.symm)
    · exact ⟨a,.inr j, Or.inr (by rw [ha]; rfl), by simp⟩
    · exfalso
      apply no_redundancy hc i
      refine ⟨(c.1 i).2.1,(hc.1.1 i).2,b,fun x => ?_⟩
      rw [fixed,hw]; simp [read]

theorem layout_exists {c : Decision n g} (hc : Optimal n c) : Nonempty (Layout c) := by
  classical
  have ch (i : Fin g) : ∃ a w, i ∈ rawXor c →
      (((c.1 i).1,(c.1 i).2.1) = partner a w ∨
       ((c.1 i).2.1,(c.1 i).1) = partner a w) ∧ w ≠ .inl a := by
    by_cases hi : i ∈ rawXor c
    · obtain ⟨a,w,h⟩ := xor_pins hc i hi
      exact ⟨a,w,fun _ => h⟩
    exact ⟨fun _ => false, .inr i, fun h => (hi h).elim⟩
  choose a w hw using ch
  refine ⟨⟨a,w,fun i h => (hw i h).1, fun i h => (hw i h).2, ?_⟩⟩
  have base (i : Fin g) (hi : i ∈ rawXor c) :
      ∃ b, ∀ x, run c x g i = xor
        (xor (x (a i)) (read x (run c x g) (partner (a i) (w i)).2)) b := by
    obtain ⟨b,hb⟩ := (Finset.mem_filter.mp
      ((Finset.mem_filter.mp hi).1 : i ∈ allXor c)).2
    refine ⟨b,fun x => ?_⟩
    rw [gate_eval hc.1.1,hb]
    rcases (hw i hi).1 with e|e
    · have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      dsimp only at e1 e2
      rw [e1,e2]; rfl
    · have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      dsimp only at e1 e2
      rw [e2,e1,Bool.xor_comm (read x _ _) (read x _ _)]; rfl
  intro i hi j hj ew ea
  obtain ⟨b,hb⟩ := base i hi
  obtain ⟨b',hb'⟩ := base j hj
  apply no_duplicates hc i j (xor b' b)
  intro x
  rw [hb,hb',ew,ea,Bool.xor_assoc _ b',← Bool.xor_assoc b',Bool.xor_self,Bool.false_xor]

end
end MCSP613
