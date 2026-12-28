import MCSP613.SmallNoThird

/-! A finite obstruction for the support with distances 1,3,4.
Coordinates are normalized by XOR with the shared endpoint. The search
checks every Boolean operation, pruning as soon as a positive and a
negative input have indistinguishable remaining wires. -/
namespace MCSP613.NoProof.Check134

inductive C where
  | a | b | c | d
  deriving DecidableEq, Fintype
open C

structure W where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def get (t : W) : C → Bool
  | a => t.a
  | b => t.b
  | c => t.c
  | d => t.d

def set (t : W) (i : C) (v : Bool) : W :=
  match i with
  | a => ⟨v,t.b,t.c,t.d⟩
  | b => ⟨t.a,v,t.c,t.d⟩
  | c => ⟨t.a,t.b,v,t.d⟩
  | d => ⟨t.a,t.b,t.c,v⟩

def op (t : W) (u v : Bool) :=
  if u then (if v then t.d else t.c) else (if v then t.b else t.a)

def allC (p : C → Bool) := p a && p b && p c && p d

def allB (p : Bool → Bool) := p false && p true
def allO (p : Op → Bool) :=
  allB fun w => allB fun x => allB fun y => allB fun z => p (op ⟨w,x,y,z⟩)

def X : W := ⟨false,false,false,false⟩
def Y : W := ⟨true,false,false,false⟩
def Z : W := ⟨false,true,true,true⟩

def neg : List W := [
  ⟨false,false,false,true⟩,⟨false,false,true,false⟩,⟨false,true,false,false⟩,
  ⟨true,true,true,true⟩,⟨true,false,false,true⟩,⟨true,false,true,false⟩,
  ⟨true,true,false,false⟩,⟨false,false,true,true⟩,⟨false,true,false,true⟩,
  ⟨false,true,true,false⟩,⟨true,false,true,true⟩,⟨true,true,false,true⟩,⟨true,true,true,false⟩]

def same (u v : W) :=
  u.a == v.a && u.b == v.b && u.c == v.c && u.d == v.d

def hit (F : W → W) : Bool :=
  let x := F X
  let y := F Y
  let z := F Z
  neg.any fun u => let v := F u; same v x || same v y || same v z

def next (F : W → W) (i j : C) (f : Op) (t : W) :=
  let u := F t
  set u i (f (get u i) (get u j))

def clear (F : W → W) (i : C) (t : W) := set (F t) i false

def three (F : W → W) (r : C) :=
  hit F || allC fun i => decide (i = r) || allC fun j =>
    decide (j = r ∨ j = i) || allO fun f => hit (clear (next F i j f) j)

def two (F : W → W) :=
  hit F || allC fun i => allC fun j =>
    decide (i = j) || allO fun f => three (clear (next F i j f) j) j

def one :=
  allC fun i => allC fun j => decide (i = j) || allO fun f => two (next id i j f)

/- Split by the ordered pin pair of the first gate. Each case
is an independent kernel check so the finite calculation has a
smaller peak memory requirement. -/
section
set_option Elab.async false
set_option maxHeartbeats 10000000

private def onPair (i j : C) :=
  decide (i = j) || allO fun f => two (next id i j f)

private theorem allC_intro (p : C → Bool) (ha : p a = true) (hb : p b = true)
    (hc : p c = true) (hd : p d = true) : allC p = true := by
  rw [allC,ha,hb,hc,hd]; rfl

private theorem pair_aa : onPair a a = true := by decide +kernel
private theorem pair_ab : onPair a b = true := by decide +kernel
private theorem pair_ac : onPair a c = true := by decide +kernel
private theorem pair_ad : onPair a d = true := by decide +kernel
private theorem pair_ba : onPair b a = true := by decide +kernel
private theorem pair_bb : onPair b b = true := by decide +kernel
private theorem pair_bc : onPair b c = true := by decide +kernel
private theorem pair_bd : onPair b d = true := by decide +kernel
private theorem pair_ca : onPair c a = true := by decide +kernel
private theorem pair_cb : onPair c b = true := by decide +kernel
private theorem pair_cc : onPair c c = true := by decide +kernel
private theorem pair_cd : onPair c d = true := by decide +kernel
private theorem pair_da : onPair d a = true := by decide +kernel
private theorem pair_db : onPair d b = true := by decide +kernel
private theorem pair_dc : onPair d c = true := by decide +kernel
private theorem pair_dd : onPair d d = true := by decide +kernel

theorem checked : one = true := by
  change allC (fun i => allC (onPair i)) = true
  apply allC_intro
  · exact allC_intro (onPair a) pair_aa pair_ab pair_ac pair_ad
  · exact allC_intro (onPair b) pair_ba pair_bb pair_bc pair_bd
  · exact allC_intro (onPair c) pair_ca pair_cb pair_cc pair_cd
  · exact allC_intro (onPair d) pair_da pair_db pair_dc pair_dd

end
end MCSP613.NoProof.Check134
