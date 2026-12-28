import MCSP613.TwoPaths

/-! Three paths cannot share a destination. At their last split, two
share a pin. A singleton on that side already leaves its pin unchanged,
which would hide the forbidden distant pair across the split. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g} {u v w d : Site n g} {i j : Fin g}
variable {s A B : Finset (Address n)} {x y z : Address n}

theorem no_split (hc : CorrectOn s c) (W : Witnesses s) (no : SmallNo n)
    (hx : x ∉ s) (hy : y ∉ s) (hz : z ∉ s) (xy : x ≠ y) (xz : x ≠ z)
    (p : Walk c (.inl x) u) (q : Walk c (.inl y) u) (r : Walk c (.inl z) v)
    (a : Sole c u i) (b : Sole c v i) (ne : u ≠ v) : False := by
  have px := p.join (.step a (.stay _))
  have pz := r.join (.step b (.stay _))
  have bad := distant_no hc no hx hz (close_separate hc W hx hz xz px pz)
  have h := through hc.1 px {z} (fun e => bad (e.symm.trans (singleton_yes hc W hz)))
  have hu : onInput c (marked {z}) u = onInput c (marked {x,z}) u := by
    rw [pair_comm x z,← off_insert hc.1 b a ne.symm r {x}]
    exact (off_insert hc.1 b a ne.symm r ∅).symm.trans (shared_hidden hc W no hx hy xy p q)
  obtain ⟨f,hf⟩ := op_at hc.1 a.pin b.pin ne
  apply h
  rw [hf,hf,hu,off_insert hc.1 a b ne p {z}]

theorem three_pins (p : u ∈ parents c i) (q : v ∈ parents c i) (r : w ∈ parents c i) :
    u = v ∨ u = w ∨ v = w := by
  simp only [parents,mem_insert,mem_singleton] at p q r
  rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> rcases r with rfl|rfl <;> simp

theorem no_three (hc : CorrectOn s c) (W : Witnesses s) (no : SmallNo n)
    (hx : x ∉ s) (hy : y ∉ s) (hz : z ∉ s)
    (p : Walk c (.inl x) d) (q : Walk c (.inl y) d) (r : Walk c (.inl z) d) :
    x = y ∨ x = z ∨ y = z := by
  by_contra! h
  obtain ⟨xy,xz,yz⟩ := h
  induction d using (measure (level (n := n) (g := g))).wf.induction with
  | h d ih =>
    rcases p.last with he|⟨j,a,rfl,pa,ha⟩
    · subst d
      rcases q.last with eq|⟨i,w,eq,_⟩
      · exact xy (Sum.inl.inj eq.symm)
      · cases eq
    obtain ⟨b,pb,hb⟩ := q.prev
    obtain ⟨e,pe,he⟩ := r.prev
    by_cases ab : a = b
    · subst b
      by_cases ae : a = e
      · subst e; exact ih a (parent_lower hc.1 ha.pin) pa pb pe
      exact no_split hc W no hx hy hz xy xz pa pb pe ha he ae
    rcases three_pins ha.pin hb.pin he.pin with h|h|h
    · exact ab h
    · subst e; exact no_split hc W no hx hz hy xz xy pa pe pb ha hb ab
    · subst e; exact no_split hc W no hy hz hx yz xy.symm pb pe pa hb ha (Ne.symm ab)

end
end MCSP613
