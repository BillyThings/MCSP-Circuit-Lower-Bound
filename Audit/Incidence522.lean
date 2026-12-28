import MCSP613.Triples

/-! A six-way bound for every induced family. Work directly with the
two physical pins of each gate. In the tight private configuration,
switch the selected candidate to one entering through the other pin. -/
namespace Incidence522
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {u : Finset (Address n)}
  {x y z : Address n} {i j k : Fin g}

theorem prior (hc : Ordered c) (h : node i ∈ parents c j) : i < j := by
  have ok : available j.val (node (n := n) i) := by
    simp only [parents,mem_insert,mem_singleton] at h
    exact h.elim (fun e => e.symm ▸ (hc j).1) (fun e => e.symm ▸ (hc j).2)
  exact ok

theorem partner {v : Site n g} (h : v ∈ parents c i) :
    ∃ w, ∀ a ∈ parents c i, a = v ∨ a = w := by
  simp only [parents,mem_insert,mem_singleton] at *
  rcases h with rfl|rfl
  · exact ⟨_,fun a ha => ha⟩
  · exact ⟨_,fun a ha => ha.symm⟩

theorem two {v w : Site n g} (h : v ∈ parents c i) (l : w ∈ parents c i)
    (ne : w ≠ v) : ∀ a ∈ parents c i, a = v ∨ a = w := by
  obtain ⟨a,ha⟩ := partner h
  exact ((ha _ l).resolve_left ne).symm ▸ ha

theorem single (hj : node i ∈ parents c j) (hx : Sum.inl x ∈ parents c j)
    (hy : Sum.inl y ∈ parents c j) : y = x := by
  simpa [node] using two hj hx (by simp [node]) _ hy

variable (D : Candidates c)

def pin (u : Finset (Address n)) (v : Site n g) :=
  u.filter fun y => Sum.inl y = v ∨ node (D.first y) = v

def claim (u : Finset (Address n)) (i : Fin g) :=
  u.filter fun y => exclusive c i (D.first y) ∧ privateCase c (D.first y) (D.triple y)

def near (u : Finset (Address n)) (x : Address n) :=
  u.filter fun y => y = x ∨ ¬ Disjoint (D.triple x) (D.triple y)

theorem pin_cap (hu : u ⊆ D.pool) (v : Site n g) : (pin D u v).card ≤ 2 := by
  rcases v with a | (r|b)
  · have h : pin D u (.inl a) ⊆ {a} := by
      intro y hy
      simpa [node] using (mem_filter.mp hy).2
    exact (card_le_card h).trans (by simp)
  · refine le_trans ?_ (parent_card c r)
    apply card_le_card_of_injOn (fun y => Sum.inl y) _ Sum.inl_injective.injOn
    intro y hy
    have eq : D.first y = r := by simpa [node] using (mem_filter.mp hy).2
    rw [← eq]
    exact D.touch y (hu (mem_filter.mp hy).1)
  · simp [pin,node]

theorem claim_cap (hu : u ⊆ D.pool) (i : Fin g) : (claim D u i).card ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hya,p,_⟩ := mem_filter.mp hy
  obtain ⟨hza,q,_⟩ := mem_filter.mp hz
  have e := p.2.2 _ q.1
  exact single p.1 (e ▸ D.touch _ (hu hza)) (D.touch _ (hu hya))

theorem trace (hu : u ⊆ D.pool) (hy : y ∈ u) (hi : i ∈ D.triple y) :
    y ∈ claim D u i ∨ ∃ v ∈ parents c i, y ∈ pin D u v := by
  have via (j) (h : Sum.inl y ∈ parents c j ∨ node (D.first y) ∈ parents c j) :
      ∃ v ∈ parents c j, y ∈ pin D u v := by
    rcases h with h|h
    · exact ⟨_,h,mem_filter.mpr ⟨hy,Or.inl rfl⟩⟩
    · exact ⟨_,h,mem_filter.mpr ⟨hy,Or.inr rfl⟩⟩
  have first := via _ (Or.inl (D.touch y (hu hy)))
  rcases D.form y (hu hy) with ⟨a,b,e,ha,hb⟩|⟨a,b,e,ha,hb⟩
  · simp only [e,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact Or.inr first
    · exact Or.inr (via _ ha)
    · exact Or.inr (via _ hb)
  · simp only [e,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact Or.inr first
    · exact Or.inl (mem_filter.mpr ⟨hy,ha,i,b,e,ha,hb⟩)
    · exact Or.inr (via _ (Or.inr hb))

theorem five (hu : u ⊆ D.pool) (i : Fin g) :
    ∃ s : Finset (Address n), s.card ≤ 5 ∧ ∀ y ∈ u, i ∈ D.triple y → y ∈ s := by
  refine ⟨claim D u i ∪ (pin D u (c.1 i).1 ∪ pin D u (c.1 i).2.1),?_,?_⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add (claim_cap D hu i)
      ((card_union_le _ _).trans (Nat.add_le_add (pin_cap D hu _) (pin_cap D hu _))))
  intro y hy hit
  rcases trace D hu hy hit with h|⟨v,hv,h⟩
  · exact mem_union_left _ h
  simp only [parents,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact mem_union_right _ (mem_union_left _ h)
  · exact mem_union_right _ (mem_union_right _ h)

/-- A slot touched by x costs one more pin, plus at most one private claim. -/
theorem extra (hu : u ⊆ D.pool) (hx : x ∈ u) {s : Finset (Address n)}
    (hs : ∀ y ∈ u, D.first x ∈ D.triple y → y ∈ s)
    (h : Sum.inl x ∈ parents c i ∨ node (D.first x) ∈ parents c i) :
    ∃ t : Finset (Address n), t.card ≤ 2 ∧
      ∀ y ∈ u, i ∈ D.triple y → y ∈ s ∨ y ∈ t ∨ y ∈ claim D u i := by
  have focus : ∃ v ∈ parents c i, pin D u v ⊆ s := by
    rcases h with h|h
    · refine ⟨_,h,?_⟩
      intro y hy
      have e : y = x := by simpa [node] using (mem_filter.mp hy).2
      exact e.symm ▸ hs x hx (first_mem D x (hu hx))
    · refine ⟨_,h,?_⟩
      intro y hy
      have e : D.first y = D.first x := by simpa [node] using (mem_filter.mp hy).2
      have hya := (mem_filter.mp hy).1
      exact hs _ hya (e ▸ first_mem D y (hu hya))
  obtain ⟨v,hv,hvs⟩ := focus
  obtain ⟨w,hw⟩ := partner hv
  refine ⟨_,pin_cap D hu w,?_⟩
  intro y hy hi
  rcases trace D hu hy hi with a|⟨b,hb,a⟩
  · exact Or.inr (Or.inr a)
  rcases hw _ hb with rfl|rfl
  · exact Or.inl (hvs a)
  · exact Or.inr (Or.inl a)

theorem conflict (hu : u ⊆ D.pool) (hx : x ∈ u) (h : y ∈ near D u x) :
    y ∈ u ∧ ∃ i ∈ D.triple x, i ∈ D.triple y := by
  obtain ⟨hy,e⟩ := mem_filter.mp h
  refine ⟨hy,?_⟩
  rcases e with rfl|e
  · exact ⟨_,first_mem D _ (hu hx),first_mem D _ (hu hx)⟩
  · exact not_disjoint_iff.mp e

/-- No private triples. An earliest first gate is charged directly
through raw pins. Each other gate can introduce only two new names. -/
theorem ordinary (hc : Ordered c) (hu : u ⊆ D.pool) (hne : u.Nonempty)
    (none : ∀ y ∈ u, ¬privateCase c (D.first y) (D.triple y)) :
    ∃ i ∈ u, (near D u i).card ≤ 6 := by
  obtain ⟨x,hx,least⟩ := exists_min_image u D.first hne
  let s := u.filter fun y => Sum.inl y ∈ parents c (D.first x)
  have small : s.card ≤ 2 := by
    refine le_trans ?_ (parent_card c (D.first x))
    apply card_le_card_of_injOn (fun y => Sum.inl y) _ Sum.inl_injective.injOn
    exact fun _ h => (mem_filter.mp h).2
  have clean (a) (y) (h : y ∈ claim D u a) : False :=
    none y (mem_filter.mp h).1 (mem_filter.mp h).2.2
  have initial (y) (hy : y ∈ u) (hi : D.first x ∈ D.triple y) : y ∈ s := by
    rcases trace D hu hy hi with h|⟨v,hv,h⟩
    · exact (clean _ _ h).elim
    rcases (mem_filter.mp h).2 with e|e
    · exact mem_filter.mpr ⟨hy,e.symm ▸ hv⟩
    · exact (not_lt_of_ge (least y hy) (prior hc (e.symm ▸ hv))).elim
  obtain ⟨a,b,e,ha,hb⟩ := (D.form _ (hu hx)).resolve_right (none x hx)
  obtain ⟨t,ht,ta⟩ := extra D hu hx initial ha
  obtain ⟨r,hr,rb⟩ := extra D hu hx initial hb
  refine ⟨x,hx,le_trans (card_le_card (t := s ∪ (t ∪ r)) ?_) ?_⟩
  · intro y hy
    obtain ⟨hyu,i,hi,hit⟩ := conflict D hu hx hy
    simp only [e,mem_insert,mem_singleton] at hi
    simp only [mem_union]
    rcases hi with rfl|rfl|rfl
    · exact Or.inl (initial y hyu hit)
    · exact (ta y hyu hit).imp_right fun h => Or.inl (h.resolve_right (clean _ _))
    · exact (rb y hyu hit).imp_right fun h => Or.inr (h.resolve_right (clean _ _))
  · exact (card_union_le _ _).trans (Nat.add_le_add small
      ((card_union_le _ _).trans (Nat.add_le_add ht hr)))

/-- If the successor w of a private first gate reads the common first
gate of y and z, and y uses w, select y. Its two shared gates contribute
only x,y,z. Even a private claim on the third gate is affordable. -/
theorem pivot (hc : Ordered c) (hu : u ⊆ D.pool) (hx : x ∈ u) (hy : y ∈ u)
    (hz : z ∈ u) (ne : z ≠ y) (eq : D.first z = D.first y)
    {w : Fin g} (hj : node i ∈ parents c (D.first x))
    (hw : node (D.first x) ∈ parents c w)
    (clean : ∀ a, a ∉ claim D u w)
    (hk : node (D.first y) ∈ parents c w) (hyw : w ∈ D.triple y) :
    (near D u y).card ≤ 6 := by
  have raw := two (D.touch y (hu hy)) (eq ▸ D.touch z (hu hz)) (by simp [ne])
  have noComp (a : Fin g) (h : node a ∈ parents c (D.first y)) : False := by
    simpa [node] using raw _ h
  have diff : D.first y ≠ D.first x := fun e => noComp _ (e.symm ▸ hj)
  have comp := two hw hk (by simp [node,diff])
  let s : Finset (Address n) := {x,y,z}
  have small : s.card ≤ 3 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right (card_singleton _).le _)) _)
  have initial (a) (ha : a ∈ u) (hit : D.first y ∈ D.triple a) : a ∈ s := by
    rcases trace D hu ha hit with h|⟨v,hv,h⟩
    · have e := (mem_filter.mp h).2.1.2.2 _ hk
      have bad := comp _ (e.symm ▸ D.touch a (hu ha))
      simp [node] at bad
    rcases (mem_filter.mp h).2 with e|e
    · have alt : a = y ∨ a = z := by simpa using raw (.inl a) (e.symm ▸ hv)
      exact mem_insert_of_mem (by simpa using alt)
    · exact (noComp _ (e.symm ▸ hv)).elim
  have successor (a) (ha : a ∈ u) (hit : w ∈ D.triple a) : a ∈ s := by
    rcases trace D hu ha hit with h|⟨v,hv,h⟩
    · exact (clean _ h).elim
    rcases (mem_filter.mp h).2 with e|e
    · have bad := comp _ (e.symm ▸ hv)
      simp [node] at bad
    have alt : D.first a = D.first x ∨ D.first a = D.first y := by
      simpa [node] using comp (node (D.first a)) (e.symm ▸ hv)
    rcases alt with f|f
    · exact mem_insert.mpr (Or.inl (single hj (D.touch x (hu hx)) (f ▸ D.touch a (hu ha))))
    · exact initial a ha (f ▸ first_mem D a (hu ha))
  obtain ⟨a,b,e,ha,hb⟩ := (D.form y (hu hy)).resolve_right (by
    rintro ⟨a,_,_,ha,_⟩
    exact noComp _ ha.1)
  have third : ∃ l, (Sum.inl y ∈ parents c l ∨ node (D.first y) ∈ parents c l) ∧
      D.triple y = {D.first y,w,l} := by
    have neq := (prior hc hk).ne.symm
    simp only [e,mem_insert,mem_singleton,neq,false_or] at hyw
    rcases hyw with rfl|rfl
    · exact ⟨_,hb,e⟩
    · exact ⟨_,ha,by ext; simp [e,or_comm]⟩
  obtain ⟨l,hl,el⟩ := third
  obtain ⟨t,ht,rest⟩ := extra D hu hy initial hl
  refine le_trans (card_le_card (t := s ∪ (t ∪ claim D u l)) ?_) ?_
  · intro a ha
    obtain ⟨ha',j,hj,hit⟩ := conflict D hu hy ha
    simp only [el,mem_insert,mem_singleton] at hj
    simp only [mem_union]
    rcases hj with rfl|rfl|rfl
    · exact Or.inl (initial a ha' hit)
    · exact Or.inl (successor a ha' hit)
    · exact rest a ha' hit
  · exact (card_union_le _ _).trans (Nat.add_le_add small
      ((card_union_le _ _).trans (Nat.add_le_add ht (claim_cap D hu _))))

/-- At a latest private first gate, the private predecessor h accounts
for up to five candidates. If w adds two new ones, use the pivot lemma. -/
theorem latest (hc : Ordered c) (hu : u ⊆ D.pool) (hx : x ∈ u)
    (hp : privateCase c (D.first x) (D.triple x))
    (last : ∀ a ∈ u, privateCase c (D.first a) (D.triple a) → D.first a ≤ D.first x) :
    ∃ i ∈ u, (near D u i).card ≤ 6 := by
  obtain ⟨h,w,e,hh,hw⟩ := hp
  have clean (a : Fin g) (ha : D.first x ≤ a) (y) (hy : y ∈ claim D u a) : False := by
    obtain ⟨hyu,pr,pc⟩ := mem_filter.mp hy
    exact (not_lt_of_ge ((last _ hyu pc).trans ha)) (prior hc pr.1)
  have cw := clean w (prior hc hw).le
  obtain ⟨s,hs,cover⟩ := five D hu h
  have sx := cover x hx (by simp [e])
  have mid (a) (ha : a ∈ u) (hit : D.first x ∈ D.triple a) : a ∈ s := by
    rcases trace D hu ha hit with b|⟨v,hv,b⟩
    · exact (clean _ le_rfl _ b).elim
    have alt := two hh.1 (D.touch x (hu hx)) (by simp [node]) v hv
    rcases alt with rfl|rfl
    · have eh : D.first a = h := by simpa [node] using (mem_filter.mp b).2
      exact cover _ ha (eh ▸ first_mem D a (hu ha))
    · have ex : a = x := by simpa [node] using (mem_filter.mp b).2
      exact ex.symm ▸ sx
  let t := near D u x \ s
  by_cases few : t.card ≤ 1
  · have bound := card_le_card (show near D u x ⊆ s ∪ t from by
      intro y hy
      by_cases h : y ∈ s
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hy,h⟩))
    exact ⟨x,hx,bound.trans ((card_union_le _ _).trans (Nat.add_le_add hs few))⟩
  obtain ⟨v,hv⟩ := partner hw
  have new (a) (ha : a ∈ t) : a ∈ u ∧ w ∈ D.triple a ∧ v ∈ parents c w ∧
      (Sum.inl a = v ∨ node (D.first a) = v) := by
    obtain ⟨ha,ns⟩ := mem_sdiff.mp ha
    obtain ⟨hau,j,hj,hit⟩ := conflict D hu hx ha
    simp only [e,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact (ns (mid _ hau hit)).elim
    · exact (ns (cover _ hau hit)).elim
    refine ⟨hau,hit,?_⟩
    rcases trace D hu hau hit with p|⟨b,hb,p⟩
    · exact (cw _ p).elim
    rcases hv _ hb with eq|eq
    · have ef : D.first a = D.first x := by
        simpa [node,eq] using (mem_filter.mp p).2
      exact (ns (mid _ hau (ef ▸ first_mem D a (hu hau)))).elim
    · exact eq ▸ And.intro hb (mem_filter.mp p).2
  rw [card_le_one] at few
  push_neg at few
  obtain ⟨z,hz,y,hy,ne⟩ := few
  obtain ⟨hyu,hyw,hv',hyv⟩ := new y hy
  obtain ⟨hzu,_,_,hzv⟩ := new z hz
  rcases hyv with rfl|rfl
  · simp [node,ne] at hzv
  · have eq : D.first z = D.first y := by simpa [node] using hzv
    exact ⟨y,hyu,pivot D hc hu hx hyu hzu ne eq hh.1 hw cw hv' hyw⟩

theorem six (hc : Ordered c) (D : Candidates c) :
    ∀ u ⊆ D.pool, u.Nonempty → ∃ i ∈ u,
      (u.filter (fun j => j = i ∨ ¬ Disjoint (D.triple i) (D.triple j))).card ≤ 6 := by
  intro u hu hne
  let priv := u.filter fun y => privateCase c (D.first y) (D.triple y)
  by_cases h : priv.Nonempty
  · obtain ⟨x,hx,largest⟩ := exists_max_image priv D.first h
    obtain ⟨hx',p⟩ := mem_filter.mp hx
    exact latest D hc hu hx' p (fun _ ha pa => largest _ (mem_filter.mpr ⟨ha,pa⟩))
  · exact ordinary D hc hu hne (fun y hy p => h ⟨y,mem_filter.mpr ⟨hy,p⟩⟩)

theorem collision_bound (hc : Ordered c) (D : Candidates c) : Peelable D.pool D.triple := by
  intro u hu hne
  obtain ⟨x,hx,h⟩ := six hc D u hu hne
  exact ⟨x,hx,le_trans h (by decide)⟩

end
end Incidence522
#check Incidence522.six
#print axioms Incidence522.six
#print axioms Incidence522.collision_bound
