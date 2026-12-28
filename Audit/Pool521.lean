import MCSP613

/-! Independent construction of the original candidate data. In particular
the derivation of the triples does not use simultaneous deletion. -/
namespace Pool521
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {x : Address n} {i j : Fin g}

/-- One NO table suffices to supply a NO table on either slice of any input. -/
theorem slice (hs : desc n < size n) (x : Address n) (b : Bool) :
    ∃ t : Table n, t x = b ∧ ¬Yes n t := by
  have no : ∃ u, ¬Yes n u := by
    by_contra! all
    have h := yes_bound n
    have eq : univ.filter (Yes n) = univ := by ext t; simp [all]
    rw [eq,card_univ,Fintype.card_fun,Fintype.card_bool,address_card] at h
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hs)) h
  obtain ⟨u,nu⟩ := no
  by_cases e : u x = b
  · exact ⟨u,e,nu⟩
  exact ⟨opposite u,(Bool.eq_not_of_ne (Ne.symm e)).symm,mt (yes_opposite u).mp nu⟩

theorem output_varies (hc : Decides n c) (hs : desc n < size n) (x : Address n) (b : Bool) :
    ∃ t : Table n, t x = b ∧ eval c t ≠ eval c (fun _ => b) := by
  obtain ⟨t,ht,no⟩ := slice hs x b
  exact ⟨t,ht,fun eq => no ((hc.2 t).mp (eq.trans ((hc.2 _).mpr (constant_yes n b))))⟩

theorem output_slot (hc : Decides n c) (hs : desc n < size n) :
    ∃ k, c.2.1 = node k := by
  rcases e : c.2.1 with a|(k|v)
  · exact (output_not_raw hc a e).elim
  · exact ⟨k,rfl⟩
  · obtain ⟨_,_,h⟩ := output_varies hc hs (fun _ => false) false
    exact (h (by simp [eval,e,MCSP613.read])).elim

/-- A forcing corner cannot be the decision output, even with a free sign. -/
theorem internal (hc : Decides n c) (hs : desc n < size n) (x : Address n) (b : Bool)
    (hf : Frozen c (fun t => t x = b) i) : c.2.1 ≠ node i := by
  intro e
  obtain ⟨t,ht,h⟩ := output_varies hc hs x b
  obtain ⟨_,hh⟩ := hf
  exact h (by simp only [eval,e,node,MCSP613.read,hh t ht,hh (fun _ => b) rfl])

private theorem apart (t : Table n) (v : Fin g → Bool) (a : Bool) (w : Site n g)
    (ne : node i ≠ w) :
    MCSP613.read t (Function.update v i a) w = MCSP613.read t v w := by
  rcases w with _|(k|_)
  · rfl
  · change Function.update v i a k = v k
    exact Function.update_of_ne (fun e => ne (by rw [e]; rfl)) _ _
  · rfl

/-- Change any dead gate into a zero and then use single-slot elimination.
This avoids using the joint compression theorem to obtain the triples. -/
theorem child (hc : Optimal n c) (out : c.2.1 ≠ node i) :
    ∃ j, node i ∈ parents c j := by
  by_contra! unused
  let z : Site n g := .inr (.inr ())
  let d : Decision n g := (fun k => if k = i then (z,z,fun _ _ => false) else c.1 k,c.2)
  have ord : Ordered d := by
    intro k
    by_cases h : k = i
    · simp only [d,if_pos h]; exact ⟨trivial,trivial⟩
    · simp only [d,if_neg h]; exact hc.1.1 k
  have eq (t : Table n) : run d t g = Function.update (run c t g) i false := by
    apply fixed_run ord
    intro k
    by_cases h : k = i
    · subst k; simp only [d,if_pos,Function.update_self]
    · have miss := unused k
      simp only [parents,mem_insert,mem_singleton,not_or] at miss
      simp only [d,if_neg h,Function.update_of_ne h,apart _ _ _ _ miss.1,apart _ _ _ _ miss.2]
      exact gate_eval hc.1.1 t k
  have good : Optimal n d := by
    refine ⟨⟨ord,fun t => ?_⟩,hc.2⟩
    rw [← hc.1.2 t]
    unfold eval
    rw [eq]
    change xor (MCSP613.read t _ c.2.1) c.2.2 = true ↔ _
    rw [apart _ _ _ _ (Ne.symm out)]
  apply no_redundancy good i
  refine ⟨z,trivial,false,fun t => ?_⟩
  rw [eq,Function.update_self]
  rfl

/-- The only successor j of i already reads raw input x. Compute the
new value of j at i, then replace j by a signing-free copy of i.
Every gate except i, including j itself, keeps its old value. -/
theorem fuse (hc : Optimal n c) (hi : Sum.inl x ∈ parents c i)
    (hj : Sum.inl x ∈ parents c j) (priv : exclusive c i j) : False := by
  have lt := gate_before hc.1.1 priv.1
  have ne : Sum.inl x ≠ node (n := n) i := by simp [node]
  obtain ⟨f,hf⟩ := op_at hc.1.1 hj priv.1 ne
  have sel : ∃ q : Op, ∀ t, t x = q (onInput c t (c.1 i).1) (onInput c t (c.1 i).2.1) := by
    simp only [parents,mem_insert,mem_singleton] at hi
    rcases hi with h|h
    · exact ⟨fun a _ => a,fun t => by rw [← h]; rfl⟩
    · exact ⟨fun _ a => a,fun t => by rw [← h]; rfl⟩
  obtain ⟨q,hq⟩ := sel
  let combine : Gate (Address n) g :=
    ((c.1 i).1,(c.1 i).2.1,fun a b => f (q a b) ((c.1 i).2.2 a b))
  let copy : Gate (Address n) g := (node i,node i,fun a _ => a)
  let d : Decision n g :=
    (fun k => if k = j then copy else if k = i then combine else c.1 k,c.2)
  have ord : Ordered d := by
    intro k
    by_cases ej : k = j
    · subst k; simp only [d,if_pos]; exact ⟨lt,lt⟩
    by_cases ei : k = i
    · subst k; simp only [d,if_neg ej,if_pos]; exact hc.1.1 i
    · simp only [d,if_neg ej,if_neg ei]; exact hc.1.1 k
  have eq (t : Table n) :
      run d t g = Function.update (run c t g) i (run c t g j) := by
    apply fixed_run ord
    intro k
    by_cases ej : k = j
    · subst k
      simp only [d,if_pos,copy,node,MCSP613.read,Function.update_self,
        Function.update_of_ne lt.ne.symm]
    have miss : node i ∉ parents c k := fun h => ej (priv.2.2 k h)
    simp only [parents,mem_insert,mem_singleton,not_or] at miss
    by_cases ei : k = i
    · subst k
      simp only [d,if_neg ej,if_pos,combine,Function.update_self,apart _ _ _ _ miss.1,
        apart _ _ _ _ miss.2]
      change onInput c t (node j) = _
      rw [hf]
      change f (t x) (run c t g i) = _
      rw [hq t,gate_eval hc.1.1 t i]
      rfl
    · simp only [d,if_neg ej,if_neg ei,Function.update_of_ne ei,apart _ _ _ _ miss.1,
        apart _ _ _ _ miss.2]
      exact gate_eval hc.1.1 t _
  have good : Optimal n d := by
    refine ⟨⟨ord,fun t => ?_⟩,hc.2⟩
    rw [← hc.1.2 t]
    unfold eval
    rw [eq]
    change xor (MCSP613.read t _ c.2.1) c.2.2 = true ↔ _
    rw [apart _ _ _ _ (Ne.symm priv.2.1)]
  apply no_redundancy good j
  refine ⟨node i,lt,false,fun t => ?_⟩
  rw [eq,Bool.xor_false]
  simp only [node,MCSP613.read,Function.update_self,Function.update_of_ne lt.ne.symm]

/-- Pick a successor first. A third touched gate suffices. Otherwise
the successor is unique, so fusion rules out a second use of the input. -/
theorem shape (hc : Optimal n c) (he : ¬exceptional c x)
    (hi : i ∈ corners c) (pin : Sum.inl x ∈ parents c i) (out : c.2.1 ≠ node i) :
    ∃ T : Finset (Fin g), T.card = 3 ∧ (ordinaryCase c x i T ∨ privateCase c i T) := by
  obtain ⟨w,hw⟩ := child hc out
  have lt := gate_before hc.1.1 hw
  by_cases more : ∃ k : Fin g, k ≠ i ∧ k ≠ w ∧
      (Sum.inl x ∈ parents c k ∨ node i ∈ parents c k)
  · obtain ⟨k,ki,kw,hk⟩ := more
    exact ⟨{i,w,k},by simp [lt.ne,ki.symm,kw.symm],Or.inl ⟨w,k,rfl,Or.inr hw,hk⟩⟩
  have priv : exclusive c i w := by
    refine ⟨hw,out,fun k hk => ?_⟩
    by_contra h
    exact more ⟨k,(gate_before hc.1.1 hk).ne.symm,h,Or.inr hk⟩
  have only (k) (hk : Sum.inl x ∈ parents c k) : k = i := by
    by_contra h
    have e : k = w := by
      by_contra h'
      exact more ⟨k,h,h',Or.inl hk⟩
    subst k
    exact fuse hc pin hk priv
  have companion : ∃ h, exclusive c h i := by
    by_contra bad
    exact he ⟨i,hi,pin,only,⟨w,priv⟩,bad⟩
  obtain ⟨h,hp⟩ := companion
  have before := gate_before hc.1.1 hp.1
  exact ⟨{i,h,w},by simp [before.ne.symm,lt.ne,(before.trans lt).ne],
    Or.inr ⟨h,w,rfl,hp,hw⟩⟩

/-- If neither row is constant, each is one of the two permutations of
Bool. Equal rows give a signed projection and opposite rows give parity. -/
private theorem row (f : Op) (hp : ¬parityGate f)
    (hy : ¬∃ b, ∀ u v, f u v = xor v b) : ∃ b z, ∀ v, f b v = z := by
  by_contra none
  have diff (b) : f b false ≠ f b true := by
    intro e
    exact none ⟨b,f b true,fun v => by cases v <;> simp [e]⟩
  have r (b v) : f b v = xor v (f b false) := by
    cases v
    · simp
    · simpa using Bool.eq_not_of_ne (diff b).symm
  by_cases eq : f false false = f true false
  · apply hy
    refine ⟨f true false,fun u v => ?_⟩
    rw [r u v]
    cases u <;> simp [eq]
  apply hp
  refine ⟨f false false,fun u v => ?_⟩
  rw [r u v]
  cases u
  · simp
  · rw [Bool.eq_not_of_ne (Ne.symm eq)]
    cases v <;> cases f false false <;> rfl

/-- Raw x forces a constant on one slice, for any other input to the
gate, including a wire computed from x itself. -/
theorem force (hc : Optimal n c) (hi : i ∈ corners c) (pin : Sum.inl x ∈ parents c i) :
    ∃ b, Frozen c (fun t => t x = b) i := by
  have hp : ¬parityGate (c.1 i).2.2 :=
    fun p => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,p⟩)
  simp only [parents,mem_insert,mem_singleton] at pin
  rcases pin with h|h
  · have hy : ¬∃ b, ∀ u v, (c.1 i).2.2 u v = xor v b := by
      rintro ⟨b,hb⟩
      exact no_redundancy hc i ⟨_,(hc.1.1 i).2,b,fun t => by rw [gate_eval hc.1.1,hb]⟩
    obtain ⟨b,z,hz⟩ := row _ hp hy
    exact ⟨b,z,fun t ht => by rw [gate_eval hc.1.1,← h]; simp [MCSP613.read,ht,hz]⟩
  · have hx : ¬∃ b, ∀ u v, (c.1 i).2.2 v u = xor v b := by
      rintro ⟨b,hb⟩
      exact no_redundancy hc i ⟨_,(hc.1.1 i).1,b,fun t => by rw [gate_eval hc.1.1,hb]⟩
    have flip : ¬parityGate (fun u v => (c.1 i).2.2 v u) := by
      rintro ⟨b,hb⟩
      exact hp ⟨b,fun u v => by rw [Bool.xor_comm u v]; exact hb v u⟩
    obtain ⟨b,z,hz⟩ := row _ flip hx
    exact ⟨b,z,fun t ht => by rw [gate_eval hc.1.1,← h]; simp [MCSP613.read,ht,hz]⟩

/-- Any nonexceptional direct address admits a triple. The witnesses
are chosen before selecting a subset of the pool or fixing other bits. -/
theorem local_data (hc : Optimal n c) (hs : desc n < size n)
    (hx : x ∈ direct c \ exceptions c) :
    ∃ (j : Fin g) (b : Bool) (T : Finset (Fin g)),
      T.card = 3 ∧ Sum.inl x ∈ parents c j ∧
      Frozen c (fun t => t x = b) j ∧ (ordinaryCase c x j T ∨ privateCase c j T) := by
  obtain ⟨hd,he⟩ := mem_sdiff.mp hx
  have hn : ¬exceptional c x := fun h => he (mem_filter.mpr ⟨hd,h⟩)
  obtain ⟨_,j,hj,h⟩ := mem_filter.mp hd
  have pin : Sum.inl x ∈ parents c j := by
    simp only [parents,mem_insert,mem_singleton]
    exact h.imp Eq.symm Eq.symm
  obtain ⟨b,hb⟩ := force hc hj pin
  obtain ⟨T,ht,hform⟩ := shape hc hn hj pin (internal hc.1 hs x b hb)
  exact ⟨j,b,T,ht,pin,hb,hform⟩

theorem construct (hc : Optimal n c) (hs : desc n < size n) (budget : ExceptionBudget c) :
    ∃ D : Candidates c, D.pool = direct c \ exceptions c := by
  let pool := direct c \ exceptions c
  obtain ⟨defaultJ,_⟩ := output_slot hc.1 hs
  have aux (x : Address n) : ∃ (j : Fin g) (b : Bool) (T : Finset (Fin g)),
      x ∈ pool → T.card = 3 ∧ Sum.inl x ∈ parents c j ∧
        Frozen c (fun t => t x = b) j ∧ (ordinaryCase c x j T ∨ privateCase c j T) := by
    by_cases hx : x ∈ pool
    · obtain ⟨j,b,T,h⟩ := local_data hc hs hx
      exact ⟨j,b,T,fun _ => h⟩
    exact ⟨defaultJ,false,∅,fun h => (hx h).elim⟩
  choose j b T h using aux
  refine ⟨⟨pool,sdiff_subset,?_,j,b,T,fun x hx => (h x hx).1,fun x hx => (h x hx).2.1,
    fun x hx => (h x hx).2.2.1,fun x hx => (h x hx).2.2.2⟩,rfl⟩
  have count : pool.card + (exceptions c).card = p c :=
    card_sdiff_add_card_eq_card (show exceptions c ⊆ direct c from filter_subset _ _)
  rw [← count,Nat.cast_add]
  unfold ExceptionBudget at budget
  linarith

/-- Same hypotheses as the project, with an exact pool identity. -/
theorem build (hc : Optimal n c) (hs : desc n + 1 < size n) (budget : ExceptionBudget c) :
    ∃ D : Candidates c, D.pool = direct c \ exceptions c := construct hc (by omega) budget

end
end Pool521
#check Pool521.build
#print axioms Pool521.build
