import MCSP613.Rewire

/-! Row selection without an external rank oracle. Use the kernel of
the two-raw rows to describe the graph components. Remove redundant
anchors first, then take a minimal spanning subset. -/
namespace MCSP613
noncomputable section
open scoped Classical
open Finset
variable {n g : ℕ} {c : Decision n g}

def Spans (c : Decision n g) (s : Finset (Port c)) :=
  ∀ x y, agrees s (rowsMap c x) (rowsMap c y) → rowsMap c x = rowsMap c y

theorem rows_zero (c : Decision n g) : rowsMap c (fun _ => false) = fun _ => false := by
  have h := rows_add c (fun _ => false) (fun _ => false)
  funext i
  have hh := congrFun h i
  change rowsMap c (fun _ => false) i = xor (rowsMap c (fun _ => false) i) (rowsMap c (fun _ => false) i) at hh
  rw [Bool.xor_self] at hh
  exact hh

theorem spans_zero {s : Finset (Port c)}
    (h : ∀ x, (∀ i ∈ s, rowsMap c x i = false) → ∀ i, rowsMap c x i = false) :
    Spans c s := by
  intro x y eq
  have aux := h (addBits x y) (fun i hi => by
    rw [rows_add]; simp [addBits,eq i hi])
  funext i
  have he := aux i
  rw [rows_add] at he
  simpa [addBits] using he

theorem select_rows (s : Finset (Port c)) (hs : Spans c s) :
    ∃ t ⊆ s, Spans c t ∧ t.card ≤ size n := by
  let cand := s.powerset.filter (Spans c)
  have mem (u) : u ∈ cand ↔ u ⊆ s ∧ Spans c u := by simp [cand]
  obtain ⟨t,ht,hm⟩ := exists_min_image cand Finset.card ⟨s,(mem s).mpr ⟨by rfl,hs⟩⟩
  obtain ⟨ts,span⟩ := (mem t).mp ht
  have pivot (i : Port c) (hi : i ∈ t) :
      ∃ x, rowsMap c x i = true ∧ ∀ j ∈ t, j ≠ i → rowsMap c x j = false := by
    by_contra no
    apply not_le.mpr (card_erase_lt_of_mem hi)
    apply hm _ ((mem _).mpr ⟨(erase_subset i t).trans ts,?_⟩)
    apply spans_zero
    intro x hx j
    have ix : rowsMap c x i = false := by
      by_contra h
      exact no ⟨x,by simpa using h, fun y hy hyi => hx y (mem_erase.mpr ⟨hyi,hy⟩)⟩
    have all : agrees t (rowsMap c x) (rowsMap c (fun _ => false)) := by
      rw [rows_zero]
      intro y hy
      by_cases eq : y = i
      · exact eq.symm ▸ ix
      · exact hx y (mem_erase.mpr ⟨eq,hy⟩)
    rw [span _ _ all, rows_zero]
  have synth (v : Finset (Port c)) (hv : v ⊆ t) :
      ∃ x, ∀ i ∈ t, rowsMap c x i = decide (i ∈ v) := by
    induction v using Finset.induction_on with
    | empty => exact ⟨fun _ => false, by simp [rows_zero]⟩
    | @insert i v hi ih =>
      obtain ⟨x,hx⟩ := ih ((subset_insert _ _).trans hv)
      obtain ⟨y,hy,hrest⟩ := pivot i (hv (mem_insert_self _ _))
      refine ⟨addBits x y, fun j hj => ?_⟩
      rw [rows_add]
      by_cases e : j = i
      · subst j; simp [addBits,hx i hj,hi,hy]
      · simp [addBits,hx j hj,hrest j hj e,e]
  let f : Table n → (↥t → Bool) := fun x j => rowsMap c x j.val
  have surj : Function.Surjective f := by
    intro u
    let v := t.filter (fun i => ∃ hi : i ∈ t, u ⟨i,hi⟩ = true)
    obtain ⟨x,hx⟩ := synth v (filter_subset _ _)
    refine ⟨x,?_⟩
    funext j
    change rowsMap c x j.val = _
    rw [hx _ j.property]
    simp [v,j.property]
  have le := Fintype.card_le_of_surjective f surj
  change Fintype.card (↥t → Bool) ≤ Fintype.card (Address n → Bool) at le
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,address_card] at le
  exact ⟨t,ts,span,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le⟩

def anchor (v : Layout c) : Port c → Option (Address n)
  | .inl i => match v.other i with
    | .inl _ => none
    | .inr _ => some (v.raw i)
  | .inr a => some a.val

theorem row_shape (v : Layout c) (i : Port c) :
    match anchor v i with
    | some a => ∀ x, rowsMap c x i = x a
    | none => (∃ a b, ∀ x, rowsMap c x i = xor (x a) (x b)) ∧
              (∀ z z', sides c z i = sides c z' i) := by
  rcases i with i|a
  · rcases v.pins i.val i.property with h|h <;>
      have e1 := congrArg Prod.fst h <;> have e2 := congrArg Prod.snd h <;>
      dsimp only at e1 e2
    all_goals
      cases he : v.other i.val with
      | inl b =>
        simp only [anchor,he,rowsMap,Sum.elim_inl,sides,e1,e2,partner,rawPart,read]
        exact ⟨⟨_,_,fun _ => rfl⟩, fun _ _ => trivial⟩
      | inr j =>
        simp [anchor,he,rowsMap,e1,e2,partner,rawPart,read]
  · exact fun _ => rfl

def Component (v : Layout c) (a : Address n) : Set (Address n) :=
  {b | ∀ x, (∀ i, anchor v i = none → rowsMap c x i = false) → x a = x b}

theorem comp_eq (v : Layout c) (a b : Address n) :
    Component v a = Component v b ↔ b ∈ Component v a := by
  constructor
  · intro h; rw [h]; exact fun _ _ => rfl
  intro h
  ext z
  constructor
  · exact fun hz x hx => (h x hx).symm.trans (hz x hx)
  · exact fun hz x hx => (h x hx).trans (hz x hx)

def code (v : Layout c) (i : Port c) := (anchor v i).map (Component v)

private theorem choose_reps {I J : Type} (f : I → J) :
    ∃ r : I → I, (∀ i, f (r i) = f i) ∧ ∀ i j, f i = f j → r i = r j := by
  by_cases ha : Nonempty I
  · letI := ha
    exact ⟨fun i => Function.invFun f (f i),fun i => Function.invFun_eq ⟨i,rfl⟩,
      fun _ _ e => congrArg _ e⟩
  exact ⟨id,fun _ => rfl,fun i => (ha ⟨i⟩).elim⟩

theorem same_component (v : Layout c) {i j : Port c} (hne : anchor v i ≠ none)
    (h : code v i = code v j) (x : Table n)
    (hx : ∀ l, anchor v l = none → rowsMap c x l = false) :
    rowsMap c x i = rowsMap c x j := by
  have hi := row_shape v i
  have hj := row_shape v j
  unfold code at h
  cases ei : anchor v i with
  | none => contradiction
  | some a =>
    rw [ei] at hi h
    cases ej : anchor v j with
    | none => simp [ej] at h
    | some b =>
      rw [ej] at hj h
      simp only [Option.map,Option.some.injEq] at h
      exact (hi x).trans (((comp_eq v a b).mp h x hx).trans (hj x).symm)

theorem solve_sides (v : Layout c) (z z' : Bits c)
    (same : ∀ i j, code v i = code v j →
      addBits (sides c z) (sides c z') i = addBits (sides c z) (sides c z') j) :
    ∃ w, rowsMap c w = addBits (sides c z) (sides c z') := by
  let diff := addBits (sides c z) (sides c z')
  let val := fun a : Option (Set (Address n)) =>
    if h : ∃ i, code v i = a then diff (Classical.choose h) else false
  let w : Table n := fun a => val (some (Component v a))
  refine ⟨w,?_⟩
  funext i
  have hs := row_shape v i
  cases hi : anchor v i with
  | some a =>
    rw [hi] at hs
    have eq : code v i = some (Component v a) := by simp [code,hi]
    change rowsMap c w i = diff i
    rw [hs]
    change val (some (Component v a)) = _
    rw [← eq]
    dsimp only [val]
    rw [dif_pos (show ∃ j, code v j = code v i from ⟨i,rfl⟩)]
    exact same _ i (Classical.choose_spec (show ∃ j, code v j = code v i from ⟨i,rfl⟩))
  | none =>
    rw [hi] at hs
    obtain ⟨⟨a,b,hrow⟩,hside⟩ := hs
    have sameab : Component v a = Component v b := by
      apply (comp_eq v a b).mpr
      intro x hx
      have eq := hx i hi
      rw [hrow] at eq
      simpa using eq
    have hw : w a = w b := by simp [w,sameab]
    rw [hrow,hw]
    simp [addBits,hside z z']

theorem cut_exists (hc : Decides n c) (v : Layout c) : ∃ d : Cut c, d.side = sides c ∧ d.A = rowsMap c := by
  obtain ⟨r,hr,rep⟩ := choose_reps (code v)
  let D := univ.filter (fun i => anchor v i ≠ none ∧ r i ≠ i)
  let kept := (univ : Finset (Port c)) \ D
  let marked := D ∪ D.image r
  have mem (i) : i ∈ D ↔ anchor v i ≠ none ∧ r i ≠ i := by simp [D]
  have keep (i) : i ∈ kept ↔ i ∉ D := by simp [kept]
  have sp : Spans c kept := by
    apply spans_zero
    intro x hx i
    have edges (j) (hj : anchor v j = none) : rowsMap c x j = false :=
      hx j ((keep j).mpr (by simp [mem,hj]))
    by_cases h : i ∈ D
    · have hkeep : r i ∈ kept := (keep _).mpr (by simp [mem,rep (r i) i (hr i)])
      rw [same_component v ((mem _).mp h).1 (hr i).symm x edges,hx _ hkeep]
    exact hx i ((keep i).mpr h)
  obtain ⟨s,hs,span,bound⟩ := select_rows _ sp
  have marked_le : marked.card ≤ 2 * (Fintype.card (Port c) - s.card) := by
    have h1 := card_le_card hs
    have h2 : kept.card + D.card = Fintype.card (Port c) :=
      (card_sdiff_add_card_eq_card (subset_univ D)).trans card_univ
    have h3 : marked.card ≤ D.card + D.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    omega
  refine ⟨⟨rowsMap c,rows_add c,sides c,consistency hc.1,simulation_verdict hc,
    s,bound,span,marked,marked_le,?_⟩,rfl,rfl⟩
  intro z z' ha
  apply solve_sides v z z'
  intro i j he
  have constant (k) (hk : anchor v k = none) :
      addBits (sides c z) (sides c z') k = false := by
    have h := row_shape v k
    rw [hk] at h
    simp [addBits,h.2 z z']
  by_cases hi : anchor v i = none
  · have hj : anchor v j = none := by
      unfold code at he
      cases h : anchor v j
      · rfl
      · simp [h,hi] at he
    rw [constant _ hi, constant _ hj]
  have hj : anchor v j ≠ none := by
    intro hj
    cases e : anchor v i <;> simp [code,hj,e] at he hi
  have impossible (k) (hk : k ∈ D) :
      addBits (sides c z) (sides c z') k = false ∧
      addBits (sides c z) (sides c z') (r k) = false := by
    have f (a) (h : a ∈ marked) : addBits (sides c z) (sides c z') a = false := by
      simp [addBits,ha a h]
    exact ⟨f _ (mem_union_left _ hk),f _ (mem_union_right _ (mem_image_of_mem _ hk))⟩
  have same (k) (hk : anchor v k ≠ none) :
      addBits (sides c z) (sides c z') k = addBits (sides c z) (sides c z') (r k) := by
    by_cases e : r k = k
    · rw [e]
    have a := impossible _ ((mem _).mpr ⟨hk,e⟩)
    exact a.1.trans a.2.symm
  rw [same i hi,same j hj,rep i j he]

end
end MCSP613
