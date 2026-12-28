import MCSP613.Triples

/-! Six mutually intersecting candidates. Three gates each take a pair
of raw positions. Each pair of those gates meets at another gate.
This checks the exact Candidates interface on an ordered circuit.
The example makes no assertion of optimality or MCSP correctness. -/
namespace SixExample522
noncomputable section
open MCSP613 Finset
open scoped Classical

variable (e : Fin 6 ↪ Address 3)

/-- Gates 0,1,2 are A,B,C. Gates 3,4,5 are AB,BC,CA.
The next two gates OR their results. Four spare slots are allowed. -/
def net : Decision 3 12 :=
  (fun i => if i = 0 then (.inl (e 0),.inl (e 1),Bool.and)
    else if i = 1 then (.inl (e 2),.inl (e 3),Bool.and)
    else if i = 2 then (.inl (e 4),.inl (e 5),Bool.and)
    else if i = 3 then (node 0,node 1,Bool.and)
    else if i = 4 then (node 1,node 2,Bool.and)
    else if i = 5 then (node 2,node 0,Bool.and)
    else if i = 6 then (node 3,node 4,Bool.or)
    else (node 5,node 6,Bool.or),node 7,false)

theorem ordered : Ordered (net e) := by
  intro i
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ 6 < i := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  all_goals try simp [net,node,available] <;> decide
  simp [net,node,available,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,
    show i ≠ 3 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega,show i ≠ 6 by omega]
  omega

def slot (i : Fin 6) : Fin 12 := ⟨i.val / 2,by omega⟩

def index (x : Address 3) := Function.invFun e x

theorem back (i : Fin 6) : index e (e i) = i :=
  Function.leftInverse_invFun e.injective i

def triple (i : Fin 6) : Finset (Fin 12) :=
  if slot i = 0 then {0,3,5} else if slot i = 1 then {1,3,4} else {2,4,5}

theorem six (i : Fin 6) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega

theorem three : ∀ i, (triple i).card = 3 := by decide +kernel

theorem meet : ∀ i j, ¬ Disjoint (triple i) (triple j) := by decide +kernel

theorem pin (i : Fin 6) : Sum.inl (e i) ∈ parents (net e) (slot i) := by
  simp only [parents,mem_insert,mem_singleton]
  rcases six i with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem force (i : Fin 6) : Frozen (net e) (fun t => t (e i) = false) (slot i) := by
  refine ⟨false,fun t ht => ?_⟩
  rw [gate_eval (ordered e)]
  rcases six i with rfl|rfl|rfl|rfl|rfl|rfl
  · change (t (e 0) && t (e 1)) = false
    simp [ht]
  · change (t (e 0) && t (e 1)) = false
    simp [ht]
  · change (t (e 2) && t (e 3)) = false
    simp [ht]
  · change (t (e 2) && t (e 3)) = false
    simp [ht]
  · change (t (e 4) && t (e 5)) = false
    simp [ht]
  · change (t (e 4) && t (e 5)) = false
    simp [ht]

theorem member (i : Fin 6) : e i ∈ direct (net e) := by
  refine mem_filter.mpr ⟨mem_univ _,slot i,?_,?_⟩
  · refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
    obtain ⟨b,hb⟩ := (mem_filter.mp h).2
    have eq : ((net e).1 (slot i)).2.2 = Bool.and := by
      rcases six i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    rw [eq] at hb
    have z := hb false false
    have o := hb true false
    cases b <;> simp at z o
  · simpa [parents,touches,eq_comm] using pin e i

theorem ordinary (i : Fin 6) : ordinaryCase (net e) (e i) (slot i) (triple i) := by
  have cases : ∀ j, slot j = 0 ∨ slot j = 1 ∨ slot j = 2 := by decide +kernel
  unfold triple
  rcases cases i with h|h|h
  · rw [h]
    exact ⟨3,5,rfl,Or.inr (by simp [parents,net]),Or.inr (by simp [parents,net])⟩
  · rw [h]
    exact ⟨3,4,rfl,Or.inr (by simp [parents,net]),Or.inr (by simp [parents,net])⟩
  · rw [h]
    exact ⟨4,5,rfl,Or.inr (by simp [parents,net]),Or.inr (by simp [parents,net])⟩

def data : Candidates (net e) where
  pool := univ.image e
  subset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact member e i
  exceptions := by
    have bound : p (net e) ≤ 8 := by
      apply le_trans (card_le_univ _)
      rw [address_card]
      decide
    have r : (p (net e) : ℝ) ≤ 8 := by exact_mod_cast bound
    rw [card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]
    norm_num [size]
    linarith
  first := fun x => slot (index e x)
  bit := fun _ => false
  triple := fun x => triple (index e x)
  three := fun _ _ => three _
  touch := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [back]
    exact pin e i
  force := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [back]
    exact force e i
  form := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [back]
    exact Or.inl (ordinary e i)

theorem complete : (data e).pool.card = 6 ∧
    (∀ x y, ¬ Disjoint ((data e).triple x) ((data e).triple y)) ∧
    (∀ s, Separate s (data e).triple → s.card ≤ 1) := by
  refine ⟨?_,fun _ _ => meet _ _,?_⟩
  · change (univ.image e).card = 6
    rw [card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]
  · intro s hs
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    exact meet _ _ (hs x hx y hy ne)

theorem tight :
    ∃ c : Decision 3 12, Ordered c ∧ ∃ D : Candidates c, D.pool.card = 6 ∧
      (∀ x ∈ D.pool, D.bit x = false) ∧
      (∀ x ∈ D.pool, ∀ y ∈ D.pool, ¬ Disjoint (D.triple x) (D.triple y)) ∧
      (∀ s ⊆ D.pool, Separate s D.triple → s.card ≤ 1) ∧
      (∃ s ⊆ D.pool, Separate s D.triple ∧ s.card = 1) := by
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 6) ≤ Fintype.card (Address 3) by
      rw [Fintype.card_fin,address_card]; decide)
  obtain ⟨h,m,t⟩ := complete u
  refine ⟨net u,ordered u,data u,h,fun _ _ => rfl,fun x _ y _ => m x y,fun s _ => t s,?_⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (data u).pool.card by omega)
  refine ⟨{x},singleton_subset_iff.mpr hx,?_,card_singleton _⟩
  simp [Separate]

end
end SixExample522
#check SixExample522.tight
#print axioms SixExample522.tight
