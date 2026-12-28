import MCSP613.Corner
import MCSP613.Requests

/-! Backward requests for the output and the moving sides. The force
theorem works even for an arbitrary, possibly inconsistent port vector. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

def markedWire (c : Decision n g) : Port c → Site n g
  | .inl i => if ∃ a, (c.1 i.val).1 = .inl a then (c.1 i.val).2.1 else (c.1 i.val).1
  | .inr _ => .inr (.inr ())

def seeds (d : Cut c) := insert c.2.1 (d.marks.image (markedWire c))

theorem seed_bound (d : Cut c) : (seeds d).card ≤ 1 + 2*d.q := by
  have h : (d.marks.image (markedWire c)).card ≤ 2*d.q := card_image_le.trans d.marks_le
  exact (card_insert_le _ _).trans (by omega)

inductive Ask (d : Cut c) (K : Corners c) (x : Table n) : Site n g → Prop
  | root {w} : w ∈ seeds d → Ask d K x w
  | step (i : Fin g) (hi : i ∉ rawXor c) : Ask d K x (node i) →
      ∀ {w}, w ∈ needs K x i → Ask d K x w

def visited (d : Cut c) (K : Corners c) (x : Table n) :=
  univ.filter fun i => i ∉ rawXor c ∧ Ask d K x (node i)

def reached (d : Cut c) (K : Corners c) (x : Table n) :=
  univ.filter fun j => Ask d K x (portWire c j)

private theorem sim_trace (hc : Ordered c) (d : Cut c) (K : Corners c)
    (x : Table n) (z : Bits c) (hz : agrees (reached d K x) z (values c x))
    (i : Fin g) (hi : Ask d K x (node i)) : simulated c z i = run c x g i := by
  have ho : Ordered (replaced c z) := hc
  suffices ∀ k, ∀ j : Fin g, j.val < k → Ask d K x (node j) →
      simulated c z j = run c x g j from this g i i.isLt hi
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj hq
    rw [simulated,gate_eval ho]
    by_cases h : j ∈ rawXor c
    · simp only [replaced,dif_pos h]
      exact hz (.inl ⟨j,h⟩) (mem_filter.mpr ⟨mem_univ _,hq⟩)
    simp only [replaced,dif_neg h]
    apply force_gate hc K x (read (cutInput c z) (simulated c z)) j
    intro w hw
    have ask := Ask.step j h hq hw
    have hp := needs_parents K x j hw
    simp only [parents,mem_insert,mem_singleton] at hp
    have av : available j.val w := hp.elim
      (fun e => e.symm ▸ (hc j).1) (fun e => e.symm ▸ (hc j).2)
    rcases w with a | (l | u)
    · have ha := touched_direct j h a (hp.imp Eq.symm Eq.symm)
      simp only [read,cutInput,dif_pos ha]
      exact hz (.inr ⟨a,ha⟩) (mem_filter.mpr ⟨mem_univ _,ask⟩)
    · change l.val < j.val at av
      exact ih l (by omega) ask
    · rfl

private theorem mark_trace (hc : Ordered c) (d : Cut c) (K : Corners c)
    (x : Table n) (z : Bits c) (hz : agrees (reached d K x) z (values c x)) :
    agrees d.marks (sides c (values c x)) (sides c z) := by
  rintro (i|a) hj
  · have ask : Ask d K x (markedWire c (.inl i)) :=
      .root (mem_insert_of_mem (mem_image_of_mem _ hj))
    have aux (w : Site n g) (h : Ask d K x w) :
        read (fun _ => false) (simulated c (values c x)) w =
        read (fun _ => false) (simulated c z) w := by
      rw [simulate_values hc]
      rcases w with a | (l | u)
      · rfl
      · exact (sim_trace hc d K x z hz l h).symm
      · rfl
    simp only [sides,Sum.elim_inl]
    simp only [markedWire] at ask
    by_cases h : ∃ a, (c.1 i.val).1 = .inl a
    · rw [if_pos h] at ask
      obtain ⟨a,ha⟩ := h
      rw [ha,aux _ ask]
      rfl
    · rw [if_neg h] at ask
      obtain ⟨a,ha⟩ := (mem_filter.mp i.property).2
      have he := Or.resolve_left ha (fun hl => h ⟨a,hl⟩)
      rw [he,aux _ ask]
      rfl
  · rfl

theorem trace_forces (hc : Decides n c) (d : Cut c) (hside : d.side = sides c)
    (K : Corners c) (s : Sample n) : Forces d (probe s) (reached d K (probe s)) := by
  intro z hz
  constructor
  · rw [hside]
    exact mark_trace hc.1 d K _ z hz
  intro u hu
  have eq : read u (run c u g) c.2.1 = read (probe s) (run c (probe s) g) c.2.1 := by
    have ask : Ask d K (probe s) c.2.1 := .root (mem_insert_self _ _)
    have no := output_not_raw hc
    generalize c.2.1 = w at ask no ⊢
    rcases w with a | (j | v)
    · exact (no a rfl).elim
    · rw [← simulate_values hc.1 u, hu]
      exact sim_trace hc.1 d K _ z hz j ask
    · rfl
  have h := (hc.2 _).mpr (probe_yes s)
  unfold eval at h ⊢
  rwa [eq]

end
end MCSP613
