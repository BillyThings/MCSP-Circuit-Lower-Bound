import MCSP613

/-! Step 5.21. Two disjoint triples, each deletable under its own pin
if arbitrary redirection of surviving gates is allowed. The same six
labels cannot be deleted jointly. This is a circuit control and makes
no claim of being an MCSP decider. -/
namespace Controls521
noncomputable section
open MCSP613 Finset
open scoped Classical
variable {n : ℕ}

structure Names (n : ℕ) where
  a : Address n
  b : Address n
  x : Address n
  y : Address n
  ab : a ≠ b
  xy : x ≠ y
  xa : x ≠ a
  xb : x ≠ b
  ya : y ≠ a
  yb : y ≠ b

theorem names_exist (hn : 2 ≤ n) : Nonempty (Names n) := by
  have enough : Fintype.card (Fin 4) ≤ Fintype.card (Address n) := by
    rw [Fintype.card_fin,address_card]
    exact (show 4 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) hn)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le enough
  exact ⟨⟨e 0,e 1,e 2,e 3,by simp,by simp,by simp,by simp,by simp,by simp⟩⟩

variable (u : Names n)

def toX : Finset (Fin 6) := {0,2,4}
def toY : Finset (Fin 6) := {1,3,5}

def circuit : Decision n 6 :=
  (fun i => if i = 5 then (node 4,node 3,xor)
    else if i = 4 then (node 2,node 1,xor)
    else if i = 3 then (.inl u.y,node 1,Bool.and)
    else if i = 2 then (.inl u.x,node 0,Bool.and)
    else (.inl u.a,.inl u.b,Bool.and),
    node 5,false)

/-- Both three-slot networks use the surviving gate operations
in their original order. Only the two inputs to the last XOR can differ. -/
def dropX : Decision n 3 :=
  (fun i => if i = 2 then (node 0,node 1,xor)
    else if i = 1 then (.inl u.y,node 0,Bool.and)
    else (.inl u.a,.inl u.b,Bool.and),
    node 2,false)

def dropY : Decision n 3 :=
  (fun i => if i = 2 then (node 1,node 0,xor)
    else if i = 1 then (.inl u.x,node 0,Bool.and)
    else (.inl u.a,.inl u.b,Bool.and),
    node 2,false)

theorem six (i : Fin 6) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
theorem three (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega

theorem ordered : Ordered (circuit u) := by
  intro i
  rcases six i with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [circuit,node,available] <;> decide

theorem disjoint : toX.card = 3 ∧ toY.card = 3 ∧ Disjoint toX toY ∧ toX ∪ toY = univ := by
  decide +kernel

def redirect (c : Decision n 6) (s : Finset (Fin 6)) (d : Decision n 3) (x : Address n) :=
  Ordered d ∧ (∃ k : Fin 3 → Fin 6, StrictMono k ∧ univ.image k = univ \ s ∧
    ∀ i, (d.1 i).2.2 = (c.1 (k i)).2.2) ∧
  ∀ t : Table n, t x = false → eval d t = eval c t

def oddSlot (i : Fin 3) : Fin 6 := ⟨2*i.val+1,by omega⟩
def evenSlot (i : Fin 3) : Fin 6 := ⟨2*i.val,by omega⟩

theorem formula (t : Table n) :
    eval (circuit u) t =
      xor (xor (t u.x && (t u.a && t u.b)) (t u.a && t u.b))
        (t u.y && (t u.a && t u.b)) := by
  change xor (run (circuit u) t 6 5) false = _
  rw [Bool.xor_false]
  rfl

theorem remove_x : redirect (circuit u) toX (dropX u) u.x := by
  refine ⟨?_,⟨oddSlot,?_,by decide +kernel,?_⟩,?_⟩
  · intro i
    rcases three i with rfl|rfl|rfl <;> simp [dropX,node,available]
  · intro i j h
    simp only [oddSlot,Fin.lt_def] at *
    omega
  · intro i
    rcases three i with rfl|rfl|rfl <;> rfl
  · intro t ht
    rw [formula,ht,Bool.false_and,Bool.false_xor]
    change xor (run (dropX u) t 3 2) false = _
    rw [Bool.xor_false]
    rfl

theorem remove_y : redirect (circuit u) toY (dropY u) u.y := by
  refine ⟨?_,⟨evenSlot,?_,by decide +kernel,?_⟩,?_⟩
  · intro i
    rcases three i with rfl|rfl|rfl <;> simp [dropY,node,available]
  · intro i j h
    simp only [evenSlot,Fin.lt_def] at *
    omega
  · intro i
    rcases three i with rfl|rfl|rfl <;> rfl
  · intro t ht
    rw [formula,ht,Bool.false_and,Bool.xor_false]
    change xor (run (dropY u) t 3 2) false = _
    rw [Bool.xor_false]
    rfl

def sample (p q : Bool) : Table n :=
  fun z => if z = u.a then p else if z = u.b then q else false

theorem pinned (p q : Bool) : pins {u.x,u.y} false (sample u p q) := by
  intro z hz
  rcases mem_insert.mp hz with rfl|h
  · simp [sample,u.xa,u.xb]
  · rw [mem_singleton.mp h]
    simp [sample,u.ya,u.yb]

theorem and_on_square (p q : Bool) :
    eval (circuit u) (sample u p q) = (p && q) := by
  simp [formula,sample,u.xa,u.xb,u.ya,u.yb,u.ab.symm]

/-- Any gate-free signed output wire has no essential dependence on at
least one of a,b. The joint subcube still requires both variables. -/
theorem impossible : ¬ ∃ d : Decision n 0, ∀ t, pins {u.x,u.y} false t →
    eval d t = eval (circuit u) t := by
  rintro ⟨⟨_,w,sg⟩,hd⟩
  have h11 := (hd _ (pinned u true true)).trans (and_on_square u true true)
  have h10 := (hd _ (pinned u true false)).trans (and_on_square u true false)
  have h01 := (hd _ (pinned u false true)).trans (and_on_square u false true)
  rcases w with z | (j|k)
  · by_cases e : z = u.a
    · simp [eval,MCSP613.read,sample,e] at h11 h10
      simp_all
    · simp [eval,MCSP613.read,sample,e] at h11 h01
      simp_all
  · exact Fin.elim0 j
  · simp [eval,MCSP613.read] at h11 h10
    simp_all

theorem x_private : privateCase (circuit u) 2 toX := by
  refine ⟨0,4,?_,⟨?_,?_,?_⟩,?_⟩
  · decide +kernel
  · simp [parents,circuit]
  · simp [circuit,node]
  · intro j
    rcases six j with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [parents,circuit,node]
  · simp [parents,circuit]

theorem x_frozen : Frozen (circuit u) (fun t => t u.x = false) 2 := by
  refine ⟨false,fun t h => ?_⟩
  change (t u.x && (t u.a && t u.b)) = false
  rw [h,Bool.false_and]

theorem y_frozen : Frozen (circuit u) (fun t => t u.y = false) 3 := by
  refine ⟨false,fun t h => ?_⟩
  change (t u.y && (t u.a && t u.b)) = false
  rw [h,Bool.false_and]

theorem leak : node 1 ∈ parents (circuit u) 4 ∧ ¬ exclusive (circuit u) 1 3 := by
  have hp : node 1 ∈ parents (circuit u) 4 := by simp [parents,circuit]
  exact ⟨hp,fun h => (by decide : (4:Fin 6) ≠ 3) (h.2.2 4 hp)⟩

/-- Even after imposing both pins, the second copy B is still read by
a nonconstant gate K. Enlarging the deletion set cannot hide this. -/
theorem failed_privacy (T : Finset (Fin 6)) :
    ¬ PrivateTo (circuit u) T (pins {u.x,u.y} false) 1 := by
  intro h
  obtain ⟨_,v,hv⟩ := h.2 4 (leak u).1
  have eq := (hv _ (pinned u false false)).trans (hv _ (pinned u true true)).symm
  have val (p q : Bool) : run (circuit u) (sample u p q) 6 4 = (p && q) := by
    let t := sample u p q
    change xor (t u.x && (t u.a && t u.b)) (t u.a && t u.b) = _
    simp [t,sample,u.xa,u.xb,u.ab.symm]
  rw [val,val] at eq
  exact Bool.false_ne_true eq

theorem not_removable (T : Finset (Fin 6)) :
    ¬ Removable (circuit u) T (pins {u.x,u.y} false) 1 := by
  have val (p q : Bool) : run (circuit u) (sample u p q) 6 1 = (p && q) := by
    change (sample u p q u.a && sample u p q u.b) = _
    simp [sample,u.ab.symm]
  rintro (⟨b,hb⟩|⟨w,hw,f,hf⟩|hp)
  · have eq := (hb _ (pinned u false false)).trans (hb _ (pinned u true true)).symm
    rw [val,val] at eq
    exact Bool.false_ne_true eq
  · have h11 := hf _ (pinned u true true)
    have h10 := hf _ (pinned u true false)
    have h01 := hf _ (pinned u false true)
    rw [val] at h11 h10 h01
    simp [parents,circuit] at hw
    rcases hw with rfl|rfl
    · simp [onInput,MCSP613.read,sample] at h11 h10
      simp_all
    · simp [onInput,MCSP613.read,sample,u.ab.symm] at h11 h01
      simp_all
  · exact failed_privacy u T hp

/-- The second copy is a function of the first, but that first copy is
not an actual parent. The two copies cannot point at one another. -/
theorem sibling_alias (t : Table n) :
    run (circuit u) t 6 1 = onInput (circuit u) t (node 0) ∧
    node 0 ∉ parents (circuit u) 1 := by
  exact ⟨rfl, by simp [parents,circuit,node]⟩

theorem warning (hn : 2 ≤ n) :
    ∃ u : Names n, Ordered (circuit u) ∧ toX.card = 3 ∧ toY.card = 3 ∧
      Disjoint toX toY ∧ toX ∪ toY = univ ∧
      redirect (circuit u) toX (dropX u) u.x ∧
      redirect (circuit u) toY (dropY u) u.y ∧
      (¬ ∃ d : Decision n 0, ∀ t, pins {u.x,u.y} false t → eval d t = eval (circuit u) t) ∧
      (∀ T, ¬ Removable (circuit u) T (pins {u.x,u.y} false) 1) := by
  obtain ⟨v⟩ := names_exist hn
  obtain ⟨nx,ny,sep,all⟩ := disjoint
  exact ⟨v,ordered v,nx,ny,sep,all,remove_x v,remove_y v,impossible v,not_removable v⟩

/-- Overlap alone does not invalidate semantic removal. It invalidates
the 3 per input count. Two genuine ordinary triples can coincide. -/
def shared : Decision n 3 :=
  (fun i => if i = 2 then (node 0,node 1,xor)
    else if i = 1 then (node 0,.inl u.a,Bool.and)
    else (.inl u.x,.inl u.y,Bool.and),
    node 2,false)

theorem overlap : Ordered (shared u) ∧
    ordinaryCase (shared u) u.x 0 univ ∧ ordinaryCase (shared u) u.y 0 univ ∧
    Frozen (shared u) (fun t => t u.x = false) 0 ∧
    Frozen (shared u) (fun t => t u.y = false) 0 ∧
    (∀ t, t u.x = false ∨ t u.y = false → eval (shared u) t = false) ∧
    (({u.x,u.y} : Finset (Address n)).biUnion (fun _ => (univ : Finset (Fin 3)))).card = 3 ∧
    3 * ({u.x,u.y} : Finset (Address n)).card = 6 := by
  have all : (univ : Finset (Fin 3)) = {0,1,2} := by decide +kernel
  have form (z : Address n) : ordinaryCase (shared u) z 0 univ := by
    refine ⟨1,2,all,Or.inr ?_,Or.inr ?_⟩ <;> simp [parents,shared]
  refine ⟨?_,form _,form _,⟨false,?_⟩,⟨false,?_⟩,?_,?_,?_⟩
  · intro i
    rcases three i with rfl|rfl|rfl <;> simp [shared,node,available]
  · intro t h
    change (t u.x && t u.y) = false
    simp [h]
  · intro t h
    change (t u.x && t u.y) = false
    simp [h]
  · intro t h
    change xor (xor (t u.x && t u.y) ((t u.x && t u.y) && t u.a)) false = false
    rcases h with h|h <;> simp [h]
  · simp
  · simp [u.xy]

end
end Controls521
#check Controls521.warning
#print axioms Controls521.warning
#print axioms Controls521.overlap
