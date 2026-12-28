import MCSP613.Complement

/-! Pin accounting. Wires count distinct consumers. Repeated pins can
only reduce this count. One further use is charged for the output. -/
namespace MCSP613
noncomputable section
open Finset
open scoped Classical
variable {n g : ℕ} {c : Decision n g}

def consumers (c : Decision n g) (w : Site n g) :=
  univ.filter (fun j => w ∈ parents c j)

def degree (c : Decision n g) (w : Site n g) : ℕ :=
  (consumers c w).card + if w = c.2.1 then 1 else 0

def active (s : Finset (Address n)) (g : ℕ) : Finset (Site n g) :=
  (sᶜ.image Sum.inl) ∪ (univ.image node)

def branches (c : Decision n g) (s : Finset (Address n)) :=
  (active s g).filter fun w => 2 ≤ degree c w

def Covered (c : Decision n g) (s : Finset (Address n)) :=
  ∀ w ∈ active s g, 1 ≤ degree c w

theorem active_count (s : Finset (Address n)) :
    (active s g).card + s.card = size n + g := by
  have hd : Disjoint (sᶜ.image (Sum.inl : Address n → Site n g))
      (univ.image (node (n := n))) := by
    rw [disjoint_left]
    intro w h h'
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    obtain ⟨i,_,hi⟩ := mem_image.mp h'
    simp [node] at hi
  have inj : Function.Injective (node (n := n) (g := g)) :=
    fun i j h => by simpa [node] using h
  rw [active,card_union_of_disjoint hd,card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have h := card_compl_add_card s
  rw [address_card] at h
  omega

theorem total_uses (c : Decision n g) (a : Finset (Site n g)) :
    ∑ w ∈ a, degree c w ≤ 2*g + 1 := by
  have sum : (∑ w ∈ a, (consumers c w).card) ≤ 2*g := by
    have eq (w : Site n g) : (consumers c w).card =
        ∑ j : Fin g, if w ∈ parents c j then 1 else 0 := by simp [consumers,sum_boole]
    simp_rw [eq]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i : Fin g, 2 := by
        apply sum_le_sum
        intro i _
        rw [sum_boole,Nat.cast_id]
        exact (card_le_card (show a.filter (fun w => w ∈ parents c i) ⊆ parents c i
          from fun _ hw => (mem_filter.mp hw).2)).trans (parent_card c i)
      _ = 2*g := by simp [mul_comm]
  unfold degree
  rw [sum_add_distrib,sum_boole,Nat.cast_id]
  apply Nat.add_le_add sum
  exact card_le_one.mpr (fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem pin_account (s : Finset (Address n)) (h : Covered c s)
    (v : Finset (Site n g)) (hv : v ⊆ branches c s) :
    let outsideV := branches c s \ v
    2 * (size n + g) + 2*v.card + (∑ w ∈ outsideV, degree c w) ≤
      2 * (2*g+1) + 2*s.card := by
  let a := active s g
  let u := branches c s \ v
  have va : v ⊆ a := hv.trans (filter_subset _ _)
  have ua : u ⊆ a := sdiff_subset.trans (filter_subset _ _)
  have each (w) (hw : w ∈ a) : 2 + (if w ∈ v then 2 else 0) +
      (if w ∈ u then degree c w else 0) ≤ 2 * degree c w := by
    have lo := h w hw
    by_cases h1 : w ∈ v
    · have hd := (mem_filter.mp (hv h1)).2
      simp [h1,u]; omega
    by_cases h2 : w ∈ u
    · have hd := (mem_filter.mp (mem_sdiff.mp h2).1).2
      rw [if_neg h1,if_pos h2]; omega
    rw [if_neg h1,if_neg h2]; omega
  have hh := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← mul_sum] at hh
  have ev : a.filter (fun w => w ∈ v) = v := by ext; simp; exact fun h => va h
  have eu : a.filter (fun w => w ∈ u) = u := by ext; simp; exact fun h => ua h
  rw [ev,eu,sum_const,sum_const] at hh
  simp only [smul_eq_mul] at hh
  have h1 : a.card + s.card = size n + g := active_count s
  have h2 := total_uses c a
  change 2 * (size n + g) + 2*v.card + (∑ w ∈ u, degree c w) ≤ _
  omega

theorem price_of_branches (s : Finset (Address n)) (h : Covered c s)
    (many : size n ≤ (branches c s).card + 3 + s.card) :
    2 * size n ≤ g + 4 + 2*s.card := by
  have h1 := pin_account s h (branches c s) (by rfl)
  dsimp only at h1
  omega

end
end MCSP613
