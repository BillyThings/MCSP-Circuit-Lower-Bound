import MCSP613.Paths
import MCSP613.GroupsMetric

/-! At a first meeting, two distinct private paths arrive on different
pins. The other pin cannot see any earlier changes along the first path. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {u v w d : Site n g} {i j : Fin g}
variable {s A B : Finset (Address n)} {x y z : Address n}

theorem Walk.prev (h : Walk c (.inl x) (node i)) :
    ∃ w, Walk c (.inl x) w ∧ Sole c w i := by
  rcases h.last with h|⟨j,w,he,p,a⟩
  · cases h
  · have eq : i = j := by simpa [node] using he
    subst j; exact ⟨w,p,a⟩

theorem meet_two (hc : Ordered c) (h : x ≠ y)
    (p : Walk c (.inl x) d) (q : Walk c (.inl y) d) :
    ∃ i u v, Walk c (.inl x) u ∧ Walk c (.inl y) v ∧ Sole c u i ∧ Sole c v i ∧ u ≠ v := by
  induction d using (measure (level (n := n) (g := g))).wf.induction with
  | h d ih =>
    rcases p.last with he|⟨j,a,rfl,pa,ha⟩
    · subst d
      rcases q.last with eq|⟨i,w,eq,_⟩
      · exact (h (Sum.inl.inj eq.symm)).elim
      · cases eq
    obtain ⟨b,pb,hb⟩ := q.prev
    by_cases eq : a = b
    · subst b; exact ih a (parent_lower hc ha.pin) pa pb
    exact ⟨j,a,b,pa,pb,ha,hb,eq⟩

theorem off_pin (hc : Ordered c) (a : Sole c u i) (b : Sole c v i) (ne : u ≠ v)
    {t r : Table n} (h : ∀ l, t l ≠ r l → Walk c (.inl l) u) :
    onInput c t v = onInput c r v := by
  by_contra hd
  obtain ⟨l,hl,hp⟩ := change_trace hc (fun _ => node i)
    (fun k hk => (h k hk).join (.step a (.stay _))) v hd
  rcases hp with ⟨p,_⟩|⟨hlt,_⟩
  · exact ne (Walk.unique_pin hc (h l hl) p a b)
  · exact (not_lt.mpr (parent_lower hc b.pin).le) hlt

theorem only_insert (A : Finset (Address n)) (x k : Address n)
    (h : marked A k ≠ marked (insert x A) k) : k = x := by
  by_contra hn
  exact h (by simp [marked,hn])

theorem op_at (hc : Ordered c) (hu : u ∈ parents c i) (hv : v ∈ parents c i) (hne : u ≠ v) :
    ∃ f : Op, ∀ t, onInput c t (node i) = f (onInput c t u) (onInput c t v) := by
  simp only [parents,mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl
  · exact ⟨(c.1 i).2.2,fun t => by rw [node_eval hc,← hv.resolve_left (Ne.symm hne)]⟩
  · exact ⟨fun a b => (c.1 i).2.2 b a,fun t => by
      rw [node_eval hc,← hv.resolve_right (Ne.symm hne)]⟩

theorem marked_pins (ha : Disjoint A s) : pins s false (marked A) := by
  intro k hk
  exact decide_eq_false (fun h => disjoint_left.mp ha h hk)

theorem verdict (hc : CorrectOn s c) (ha : Disjoint A s) :
    eval c (marked A) = true ↔ Yes n (marked A) := hc.2 _ (marked_pins ha)

theorem off_insert (hc : Ordered c) (a : Sole c u i) (b : Sole c v i)
    (ne : u ≠ v) (p : Walk c (.inl x) u) (A : Finset (Address n)) :
    onInput c (marked A) v = onInput c (marked (insert x A)) v :=
  off_pin hc a b ne (fun k hk => (only_insert A x k hk).symm ▸ p)

theorem through (hc : Ordered c) (p : Walk c (.inl x) d) (A : Finset (Address n))
    (h : eval c (marked A) ≠ eval c (marked (insert x A))) :
    onInput c (marked A) d ≠ onInput c (marked (insert x A)) d :=
  fun he => h (cut_output hc (fun k hk => (only_insert A x k hk).symm ▸ p) he)

theorem opposite_same (a b c : Bool) (h : a ≠ c) (k : b ≠ c) : a = b :=
  (Bool.eq_not_of_ne h).trans (Bool.eq_not_of_ne k).symm

theorem first_use (hc : CorrectOn s c) (no : SmallNo n) (W : Witnesses s)
    (hx : x ∉ s) : 1 ≤ degree c (.inl x) := by
  obtain ⟨y,hy,hd⟩ := W.far x
  have h0 := (verdict hc (A := {y}) (by simp [hy])).mpr (W.one y)
  have h1 := mt (verdict hc (A := {x,y}) (by simp [hx,hy])).mp (no.pair _ _ hd)
  have ne : eval c (marked {y}) ≠ eval c (marked {x,y}) := fun e => h1 (e.symm.trans h0)
  by_cases ho : Sum.inl x = c.2.1
  · simp [degree,ho]
  have ht : onInput c (marked {y}) c.2.1 ≠ onInput c (marked {x,y}) c.2.1 :=
    fun e => ne (congrArg (fun b => xor b c.2.2) e)
  by_contra h
  have hzero : (consumers c (.inl x)).card = 0 := by unfold degree at h; omega
  have eq (j) (w : Site n g) (hw : w ∈ parents c j) : w ≠ Sum.inl x := by
    intro e; subst w
    have : j ∈ consumers c (.inl x) := mem_filter.mpr ⟨mem_univ _,hw⟩
    simp [card_eq_zero.mp hzero] at this
  have hread (w : Site n g) (he : w ≠ .inl x) :
      read (marked {y}) (run c (marked {y}) g) w =
      read (marked {x,y}) (run c (marked {y}) g) w := by
    rcases w with a|(j|o)
    · exact Classical.byContradiction (fun h => he (congrArg Sum.inl (only_insert {y} x a h)))
    · rfl
    · rfl
  have he : run c (marked {x,y}) g = run c (marked {y}) g := by
    apply fixed_run hc.1
    intro j
    rw [gate_eval hc.1,hread _ (eq j _ (by simp [parents])),hread _ (eq j _ (by simp [parents]))]
  apply ht
  unfold onInput
  rw [he,hread _ (Ne.symm ho)]

end
end MCSP613
