import FourCheck520
/-! Two explicit four-gate generators for the singleton extensions.
The unpinned coordinates may have arbitrary indices and signs. -/
namespace FourYes520
noncomputable section
open MCSP613 MCSP613.NoProof MCSP613.NoProof.Check134 Finset
open scoped Classical
variable {n : ℕ}

theorem four_gates (hn : 4 ≤ n) (i j k l m : Fin n) (f g h u : Op) :
    SmallYes.Built 4 (fun z : Address n =>
      u (h (f (z i) (z j)) (z m)) (g (z k) (z l)) = true) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let r : Fin n := ⟨2,by omega⟩
  let q : Fin n := ⟨3,hn⟩
  let A : Gate (Fin n) n := (.inl i,.inl j,f)
  let B : Gate (Fin n) n := (.inl k,.inl l,g)
  let R : Gate (Fin n) n := (.inr (.inl a),.inl m,h)
  let Q : Gate (Fin n) n := (.inr (.inl r),.inr (.inl b),u)
  let d : SmallYes.Gen n :=
    (fun v => if v = q then Q else if v = r then R else if v = b then B else A,
     .inr (.inl q),false)
  have ord : Ordered d := by
    intro v
    by_cases e : v = q
    · subst v
      simp only [d,if_pos]
      exact ⟨show 2 < 3 by decide,show 1 < 3 by decide⟩
    by_cases z : v = r
    · subst v
      simp only [d,if_neg e,if_pos]
      exact ⟨show 0 < 2 by decide,trivial⟩
    by_cases t : v = b
    · simp only [d,if_neg e,if_neg z,if_pos t]; exact ⟨trivial,trivial⟩
    · simp only [d,if_neg e,if_neg z,if_neg t]; exact ⟨trivial,trivial⟩
  have ea : d.1 a = A := by simp [d,a,b,r,q]
  have eb : d.1 b = B := by simp [d,b,r,q]
  have er : d.1 r = R := by simp [d,r,q]
  have eq : d.1 q = Q := by simp [d]
  refine ⟨d,ord,Nat.lt_succ_self 3,?_⟩
  intro z
  change xor (run d z n q) false = true ↔ _
  rw [Bool.xor_false,gate_eval ord,eq]
  change u (run d z n r) (run d z n b) = true ↔ _
  rw [gate_eval ord z r,gate_eval ord z b,er,eb]
  change u (h (run d z n a) (z m)) (g (z k) (z l)) = true ↔ _
  rw [gate_eval ord z a,ea]
  rfl

def ext0 (t : W) : Bool := !((t.c && !t.b) || xor t.b (t.a && !t.d))
def ext1 (t : W) : Bool := xor t.b (t.d && !t.c) && !(t.b && !t.a)

theorem ext0_spec (t : W) : ext0 t = true ↔
    t = ⟨false,false,false,false⟩ ∨ FourCheck520.positive false t := by
  rcases t with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [ext0,FourCheck520.positive]
theorem ext1_spec (t : W) : ext1 t = true ↔
    t = ⟨true,true,true,true⟩ ∨ FourCheck520.positive false t := by
  rcases t with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [ext1,FourCheck520.positive]

def decode (x : Address n) (e : C → Fin n) (z : Address n) : W :=
  ⟨signed x e .a (z (e .a)),signed x e .b (z (e .b)),
   signed x e .c (z (e .c)),signed x e .d (z (e .d))⟩

theorem both (A : Finset (Fin n)) (x y : Address n) (S : Finset (Address n))
    (e : C → Fin n) (he : Function.Injective e) (ha : ∀ i ∈ A, ∃ v, e v = i)
    (hi : ∀ v, e v ∈ A) (word : W → Address n) (hw : ∀ t, reflects x e (word t) t)
    (hc : ∀ t, cube A x (word t)) (hx : word ⟨false,false,false,false⟩ = x)
    (hy : word ⟨true,true,true,true⟩ = y)
    (hs : ∀ t, word t ∈ S ↔ FourCheck520.positive false t) (inside : ∀ t ∈ S, cube A x t) :
    Yes n (marked (insert x S)) ∧ Yes n (marked (insert y S)) := by
  have ca : 4 ≤ A.card := by
    have sub : (univ.image e) ⊆ A := by
      intro i h
      obtain ⟨v,_,rfl⟩ := mem_image.mp h
      exact hi v
    apply le_trans _ (card_le_card sub)
    rw [card_image_of_injective _ he,card_univ]
    decide
  have hn : 4 ≤ n := by
    have := ca.trans (card_le_univ A)
    simpa using this
  unfold reflects at hw
  have dec (t : W) : decode x e (word t) = t := by
    rcases t with ⟨a,b,c,d⟩
    simp only [decode,hw,signed,Check134.get,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  have inv (z) (hz : cube A x z) : word (decode x e z) = z := by
    funext i
    by_cases m : i ∈ A
    · obtain ⟨v,rfl⟩ := ha i m
      rw [hw]
      cases v <;> simp [decode,Check134.get,signed,← Bool.xor_assoc]
    · exact (hc _ i m).trans (hz i m).symm
  have realise (f : W → Bool) (t : W) (spec : ∀ v, f v = true ↔ v = t ∨ FourCheck520.positive false v)
      (build : SmallYes.Built 4 (fun z => f (decode x e z) = true)) :
      Yes n (marked (insert (word t) S)) := by
    apply SmallYes.finish build x A ca
    intro z
    simp only [marked,decide_eq_true_eq,mem_insert]
    constructor
    · rintro ⟨hz,h⟩
      rcases (spec _).mp hz with eq|mem
      · exact Or.inl ((inv z h).symm.trans (congrArg word eq))
      · exact Or.inr (inv z h ▸ ((hs _).mpr mem))
    · rintro (rfl|h)
      · exact ⟨by rw [dec]; exact (spec _).mpr (Or.inl rfl),hc t⟩
      · have zc := inside _ h
        exact ⟨(spec _).mpr (Or.inr ((hs _).mp (by rwa [inv z zc]))),zc⟩
  constructor
  · rw [← hx]
    exact realise _ _ ext0_spec (four_gates hn (e .a) (e .d) (e .c) (e .b) (e .b)
      (fun a d => signed x e .a a && !signed x e .d d)
      (fun c b => signed x e .c c && !signed x e .b b)
      (fun p b => xor (signed x e .b b) p) (fun r q => !(q || r)))
  · rw [← hy]
    exact realise _ _ ext1_spec (four_gates hn (e .d) (e .c) (e .b) (e .a) (e .b)
      (fun d c => signed x e .d d && !signed x e .c c)
      (fun b a => signed x e .b b && !signed x e .a a)
      (fun p b => xor (signed x e .b b) p) (fun r q => r && !q))

end
end FourYes520
#check FourYes520.both
#print axioms FourYes520.both
