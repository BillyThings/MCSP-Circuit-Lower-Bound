import MCSP613.SmallNoThird

/-! A topological argument for excluding tiny supports. If even a single
private pair is impossible, the first gate must use the only repeated
wire. Its value can then replace the private input. All later gates
consume their two arguments permanently. -/
namespace MCSP613.NoProof
noncomputable section
open Finset
open scoped Classical
variable {n g k : ℕ} {c : Gen n g} {A B : Finset (Fin n)} {p : Address n}
  {S : Finset (Address n)} {F : Address n → Address n}

def Ready (c : Gen n g) (k : ℕ) (B : Finset (Fin n)) (F : Address n → Address n) :=
  ∃ w : Fin n → Site n g,
    (∀ i ∈ B, ∀ t, onInput c t (w i) = F t i) ∧
    (∀ j : Fin g, k ≤ j.val → ∀ u ∈ parents c j, available k u → ∃ i ∈ B, w i = u)

def LinearTail (c : Gen n g) := ∀ i j : Fin g, 1 ≤ i.val → 1 ≤ j.val →
  ∀ w ∈ parents c i, w ∈ parents c j → i = j

theorem last_out (h : least c A p S) (hg : 0 < g) :
    c.2.1 = node (⟨g-1,by omega⟩ : Fin g) := by
  by_contra hn
  obtain ⟨j,hj⟩ := useful h _ hn
  have lt := gate_before h.1.1 hj
  simp only [Fin.lt_def] at lt; omega

theorem output_eq (h : least c A p S) (hg : 0 < g) (hk : k ≤ g)
    (r : Ready c k B F) {x y : Address n} (he : ∀ i ∈ B, F x i = F y i)
    (last : k = g → read x (run c x g) c.2.1 = read y (run c y g) c.2.1) :
    eval c x = eval c y := by
  unfold eval
  apply congrArg (fun b => xor b c.2.2)
  by_cases e : k = g
  · exact last e
  obtain ⟨w,hw,cover⟩ := r
  have eq : ∀ m, ∀ j : Fin g, j.val < m → k ≤ j.val → run c x g j = run c y g j := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj hkj
      have pin (u : Site n g) (hu : u ∈ parents c j) :
          read x (run c x g) u = read y (run c y g) u := by
        by_cases av : available k u
        · obtain ⟨i,hi,hiu⟩ := cover j hkj u hu av
          rw [← hiu]
          exact (hw i hi x).trans ((he i hi).trans (hw i hi y).symm)
        rcases u with a | (l|o)
        · exact (av trivial).elim
        · have lt := gate_before h.1.1 (i := l) hu
          change ¬l.val < k at av
          exact ih l (by omega) (by omega)
        · exact (av trivial).elim
      rw [gate_eval h.1.1,gate_eval h.1.1,pin _ (by simp [parents]),pin _ (by simp [parents])]
  rw [last_out h hg]
  exact eq g ⟨g-1,by omega⟩ (by simp; omega) (by simp; omega)

theorem advance (h : least c A p S) (tail : LinearTail c) (hk : 1 ≤ k) (hg : k < g)
    (r : Ready c k B F) :
    ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ∃ f : Op,
      (∀ t, run c t g ⟨k,hg⟩ = f (F t a) (F t b)) ∧
      Ready c (k+1) (B.erase b) (fun t => overwrite a b f (F t)) := by
  let i : Fin g := ⟨k,hg⟩
  obtain ⟨w,hw,cover⟩ := r
  have hl : (c.1 i).1 ∈ parents c i := by simp [parents]
  have hr : (c.1 i).2.1 ∈ parents c i := by simp [parents]
  obtain ⟨a,ha,ea⟩ := cover i le_rfl _ hl (h.1.1 i).1
  obtain ⟨b,hb,eb⟩ := cover i le_rfl _ hr (h.1.1 i).2
  have ne : a ≠ b := by
    rintro rfl
    exact distinct_pin h i (ea.symm.trans eb)
  have ev (t) : run c t g i = (c.1 i).2.2 (F t a) (F t b) := by
    rw [gate_eval h.1.1,← ea,← eb,← hw _ ha,← hw _ hb]
    rfl
  refine ⟨a,ha,b,hb,ne,(c.1 i).2.2,ev,Function.update w a (node i),?_,?_⟩
  · intro j hj t
    by_cases e : j = a
    · subst j; simpa [overwrite,onInput,node,read] using ev t
    · simpa [overwrite,e] using hw j (mem_erase.mp hj).2 t
  · intro j hj u hu av
    by_cases old : available k u
    · obtain ⟨l,hl',hel⟩ := cover j (by omega) u hu old
      have notpin : u ∉ parents c i := by
        intro hpin
        have e := tail i j hk (by omega) u hpin hu
        have : i.val = k := rfl
        omega
      have nla : l ≠ a := by rintro rfl; apply notpin; rw [← hel,ea]; exact hl
      have nlb : l ≠ b := by rintro rfl; apply notpin; rw [← hel,eb]; exact hr
      exact ⟨l,mem_erase.mpr ⟨nlb,hl'⟩,by simpa [nla] using hel⟩
    · rcases u with a' | (l|o)
      · exact (old trivial).elim
      · change ¬l.val < k at old
        change l.val < k+1 at av
        have eq : l = i := Fin.ext (show l.val = k by omega)
        exact ⟨a,mem_erase.mpr ⟨ne,ha⟩,by simp [eq,node]⟩
      · exact (old trivial).elim

theorem after_collision (h : least c A p S) (tail : LinearTail c) (hk : 1 ≤ k) (hg : k < g)
    (r : Ready c k B F) :
    ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ∃ f : Op,
      ∀ x y : Address n, (∀ l ∈ B, l ≠ a → l ≠ b → F x l = F y l) →
      f (F x a) (F x b) = f (F y a) (F y b) → eval c x = eval c y := by
  obtain ⟨a,ha,b,hb,ne,f,ev,r'⟩ := advance h tail hk hg r
  refine ⟨a,ha,b,hb,ne,f,?_⟩
  intro x y eq e
  apply output_eq h (by omega) hg r'
  · intro i hi
    by_cases he : i = a
    · subst i; simpa [overwrite] using e
    · simpa [overwrite,he] using eq i (mem_erase.mp hi).2 he (mem_erase.mp hi).1
  · intro hlast
    rw [last_out h (by omega)]
    have eq : (⟨g-1,by omega⟩ : Fin g) = ⟨k,hg⟩ := Fin.ext (by simp; omega)
    rw [eq]
    exact (ev x).trans (e.trans (ev y).symm)

end
end MCSP613.NoProof
