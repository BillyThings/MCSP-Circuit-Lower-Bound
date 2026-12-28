import MCSP613.SmallNoCompress

/-! Subcube restriction, essential inputs and the one extra use available
in a generator with at most as many gates as active coordinates. -/
namespace MCSP613.NoProof
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Gen n g} {A : Finset (Fin n)} {p : Address n}
  {S : Finset (Address n)}

def cube (A : Finset (Fin n)) (p x : Address n) := ∀ j ∉ A, x j = p j
def computes (c : Gen n g) (A : Finset (Fin n)) (p : Address n) (S : Finset (Address n)) :=
  Ordered c ∧ ∀ x, cube A p x → (eval c x = true ↔ x ∈ S)
def least (c : Gen n g) (A : Finset (Fin n)) (p : Address n) (S : Finset (Address n)) :=
  computes c A p S ∧ ∀ {k : ℕ} (d : Gen n k), computes d A p S → g ≤ k
def hasGen (A : Finset (Fin n)) (p : Address n) (S : Finset (Address n)) :=
  ∃ k ≤ A.card, ∃ d : Gen n k, computes d A p S

theorem minimum_circuit (h : computes c A p S) :
    ∃ k ≤ g, ∃ d : Gen n k, least d A p S := by
  have a : ∃ k, ∃ d : Gen n k, computes d A p S := ⟨g,c,h⟩
  obtain ⟨d,hd⟩ := Nat.find_spec a
  exact ⟨Nat.find a,Nat.find_min' a ⟨c,h⟩,d,hd,fun e he => Nat.find_min' a ⟨e,he⟩⟩

theorem zero_forbid (h : least c A p S) (i : Fin g)
    (hr : Removable c {i} (cube A p) i) : False := by
  obtain ⟨k,hk,d,hd,he⟩ := compress h.1.1 {i} (cube A p)
    (fun j hj => by rwa [mem_singleton.mp hj])
  have ht := h.2 d ⟨hd,fun x hx => by rw [he x hx]; exact h.1.2 x hx⟩
  rw [card_singleton] at hk
  omega

theorem useful (h : least c A p S) (i : Fin g) (ho : c.2.1 ≠ node i) :
    ∃ j, node i ∈ parents c j := by
  by_contra hn
  exact zero_forbid h i (Or.inr (Or.inr ⟨ho,fun j hj => (hn ⟨j,hj⟩).elim⟩))

theorem live_pin (h : least c A p S) {i : Fin g} {w : Site n g}
    (hw : w ∈ parents c i) : (∃ a ∈ A, w = Sum.inl a) ∨ (∃ j, w = node j) := by
  rcases w with a | (j|u)
  · by_cases ha : a ∈ A
    · exact Or.inl ⟨a,ha,rfl⟩
    exact (zero_forbid h i (Or.inr (Or.inl
      (unary_pin h.1.1 _ _ _ hw (p a) (fun _ hx => hx a ha))))).elim
  · exact Or.inr ⟨j,rfl⟩
  · exact (zero_forbid h i (Or.inr (Or.inl
      (unary_pin h.1.1 _ _ _ hw false (fun _ _ => rfl))))).elim

theorem distinct_pin (h : least c A p S) (i : Fin g) :
    (c.1 i).1 ≠ (c.1 i).2.1 := by
  intro he
  apply zero_forbid h i
  exact Or.inr (Or.inl ⟨(c.1 i).1,by simp [parents],fun b => (c.1 i).2.2 b b,
    fun t _ => by rw [gate_eval h.1.1,← he]; rfl⟩)

theorem gate_form (h : least c A p S) (i : Fin g) :
    parityGate (c.1 i).2.2 ∨ (∃ a b, cornerOp (c.1 i).2.2 a b) := by
  rcases classify (c.1 i).2.2 with a|b|⟨f,e⟩|⟨f,e⟩
  · exact Or.inl a
  · exact Or.inr b
  · exact (zero_forbid h i (Or.inr (Or.inl ⟨(c.1 i).1,by simp [parents],f,
      fun t _ => by rw [gate_eval h.1.1,e]; rfl⟩))).elim
  · exact (zero_forbid h i (Or.inr (Or.inl ⟨(c.1 i).2.1,by simp [parents],f,
      fun t _ => by rw [gate_eval h.1.1,e]; rfl⟩))).elim

def critical (A : Finset (Fin n)) (p : Address n) (S : Finset (Address n)) (a : Fin n) :=
  ∃ x ∈ S, cube A p x ∧ flip a x ∉ S
def essential (A : Finset (Fin n)) (p : Address n) (S : Finset (Address n)) :=
  ∀ a ∈ A, critical A p S a

theorem flip_in {x : Address n} {a : Fin n} (hx : cube A p x) (ha : a ∈ A) :
    cube A p (flip a x) := by
  intro j hj
  have ne : j ≠ a := by rintro rfl; exact hj ha
  simpa [flip,flipAt,ne] using hx j hj

theorem sensitive (hc : computes c A p S) {x : Address n} (hx : x ∈ S) (hp : cube A p x)
    {a : Fin n} (ha : a ∈ A) (hn : flip a x ∉ S) : eval c x ≠ eval c (flip a x) := by
  intro he
  exact hn ((hc.2 _ (flip_in hp ha)).mp (he ▸ (hc.2 _ hp).mpr hx))

theorem output_wire (hc : computes c A p S) (he : essential A p S) (ha : 2 ≤ A.card) :
    ∃ i, c.2.1 = node i := by
  rcases ho : c.2.1 with a | (i|u)
  · obtain ⟨j,hj,ne⟩ : ∃ j ∈ A, j ≠ a := by
      by_contra! h
      have hle := card_le_card (show A ⊆ {a} from fun j hj => mem_singleton.mpr (h j hj))
      rw [card_singleton] at hle; omega
    obtain ⟨x,hx,hp,hn⟩ := he j hj
    exact (sensitive hc hx hp hj hn (by simp [eval,ho,read,flip,flipAt,ne.symm])).elim
  · exact ⟨i,rfl⟩
  · obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨x,hx,hp,hn⟩ := he j hj
    exact (sensitive hc hx hp hj hn (by simp [eval,ho,read])).elim

theorem same_out (hc : Ordered c) {x y : Address n} (ho : ∃ j, c.2.1 = node j)
    (he : ∀ j, ((∃ a, Sum.inl a ∈ parents c j ∧ x a ≠ y a) → run c x g j = run c y g j)) :
    eval c x = eval c y := by
  have eq : run c x g = run c y g := by
    suffices ∀ k, ∀ j : Fin g, j.val < k → run c x g j = run c y g j from
      funext (fun j => this g j j.isLt)
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      by_cases h : ∃ a, Sum.inl a ∈ parents c j ∧ x a ≠ y a
      · exact he j h
      have pin (w : Site n g) (hw : w ∈ parents c j) : read x (run c x g) w = read y (run c y g) w := by
        rcases w with a | (l|o)
        · exact Classical.byContradiction fun hn => h ⟨a,hw,hn⟩
        · have lt := gate_before hc (i := l) hw
          exact ih l (by omega)
        · rfl
      rw [gate_eval hc,gate_eval hc,pin _ (by simp [parents]),pin _ (by simp [parents])]
  obtain ⟨i,hi⟩ := ho
  simp [eval,hi,node,read,eq]

theorem touches_raw (hc : computes c A p S) (ho : ∃ j, c.2.1 = node j)
    {a : Fin n} (ha : a ∈ A) (h : critical A p S a) :
    ∃ i, Sum.inl a ∈ parents c i := by
  obtain ⟨x,hx,hp,hn⟩ := h
  by_contra ht
  apply sensitive hc hx hp ha hn
  apply same_out hc.1 ho
  rintro j ⟨b,hb,hn⟩
  by_cases hba : b = a
  · subst b; exact (ht ⟨j,hb⟩).elim
  · simp [flip,flipAt,hba] at hn

def sites (A : Finset (Fin n)) (g : ℕ) : Finset (Site n g) :=
  (A.image Sum.inl) ∪ (univ.image node)

theorem sites_count (A : Finset (Fin n)) (g : ℕ) :
    (sites A g).card = A.card + g := by
  have hd : Disjoint (A.image (Sum.inl : Fin n → Site n g))
      (univ.image (node (n := n))) := by
    rw [disjoint_left]
    intro w h h'
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    obtain ⟨i,_,hi⟩ := mem_image.mp h'
    simp [node] at hi
  have inj : Function.Injective (node (n := n) (g := g)) :=
    fun i j h => by simpa [node] using h
  rw [sites,card_union_of_disjoint hd,card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem wire_count (h : least c A p S) (he : essential A p S) (ha : 2 ≤ A.card) :
    A.card + g + ((sites A g).filter fun w => 2 ≤ degree c w).card ≤ 2*g + 1 := by
  have lo (w) (hw : w ∈ sites A g) : 1 ≤ degree c w := by
    by_cases ho : w = c.2.1
    · simp [degree,ho]
    have huse : (consumers c w).Nonempty := by
      rcases mem_union.mp hw with h1|h2
      · obtain ⟨a,ha',rfl⟩ := mem_image.mp h1
        obtain ⟨j,hj⟩ := touches_raw h.1 (output_wire h.1 he ha) ha' (he a ha')
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h2
        obtain ⟨j,hj⟩ := useful h i (Ne.symm ho)
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    exact le_trans (card_pos.mpr huse) (Nat.le_add_right _ _)
  have step (w) (hw : w ∈ sites A g) :
      (1 + if 2 ≤ degree c w then 1 else 0) ≤ degree c w := by
    have := lo w hw
    split <;> omega
  have hh := (sum_le_sum step).trans (total_uses c (sites A g))
  rw [sum_add_distrib,sum_const,sum_boole,Nat.cast_id,smul_eq_mul,mul_one,sites_count] at hh
  exact hh

theorem need (h : computes c A p S) (he : essential A p S) (ha : 2 ≤ A.card) :
    A.card ≤ g + 1 := by
  obtain ⟨k,hk,d,hd⟩ := minimum_circuit h
  have := wire_count hd he ha
  omega

structure Hard (A : Finset (Fin n)) (p : Address n) (S : Finset (Address n)) : Prop where
  many : 3 ≤ A.card
  few : S.card ≤ 3
  inside : ∀ x ∈ S, cube A p x
  varies : ∀ i ∈ A, ∀ b : Bool, ∃ x ∈ S, x i = b
  sharp : ∀ x ∈ S, ∀ i ∈ A, flip i x ∉ S
  asym : ∀ a b : Address n, a ≠ b → hd a b ≤ 3 → ∃ t ∈ S, triple a b t ∉ S

theorem pin (h : hasGen A p S) (he : essential A p S) (ha : 2 ≤ A.card)
    {i : Fin n} (hi : i ∈ A) (T : Finset (Address n))
    (ht : ∀ x, cube (A.erase i) p x → (x ∈ S ↔ x ∈ T)) :
    hasGen (A.erase i) p T := by
  obtain ⟨k,hk,d,hd⟩ := h
  obtain ⟨j,hj⟩ := touches_raw hd (output_wire hd he ha) hi (he i hi)
  have rem : ∀ l ∈ ({j} : Finset _), Removable d {j} (cube (A.erase i) p) l := by
    intro l hl
    rw [mem_singleton.mp hl]
    exact Or.inr (Or.inl (unary_pin hd.1 _ _ _ hj (p i) (fun x hx => hx i (by simp))))
  obtain ⟨r,hr,e,ho,heq⟩ := compress hd.1 _ _ rem
  refine ⟨r,?_,e,ho,fun x hx => ?_⟩
  · rw [card_singleton] at hr
    rw [card_erase_of_mem hi]; omega
  · have hx' : cube A p x := fun a h => hx a (fun ha => h (mem_erase.mp ha).2)
    rw [heq x hx,hd.2 x hx',ht x hx]

end
end MCSP613.NoProof
