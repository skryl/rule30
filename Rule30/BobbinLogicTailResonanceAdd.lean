import Rule30.BobbinLogicTailResonanceFeedback

/-! The number of copies of the suffix supplies two operands. Its low
digit selects the clearing signal. The next digit is added with a
weight computed by the live program, after the old count has been
written and cleared. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance
open Action (rep below)
open Drift (flat)
set_option Elab.async false
set_option maxHeartbeats 700000

theorem repeated (w : Tape) (m : Nat) : charge (rep w m)=phase m*charge w := by
  induction m with
  | zero => exact (show ∀i : Digit,0=phase 0*i by decide) _
  | succ m ih =>
    rw [rep.back,charge_add,ih,phase.add]
    exact (show ∀a b : Digit,a*b+b=(a+1)*b by decide) _ _

theorem multiply {w : Tape} {n : Nat} (h : quiet w n) (m : Nat) :
    quiet (rep w m) n ∧ rest (rep w m) n=rep (rest w n) m ∧
    delta (rep w m) n=phase m*delta w n := by
  have a := Fifo.Scale.copies (i:=flat n)
    ⟨h,(rfl : below w (flat n)=rest w n)⟩ m
  exact ⟨a.1,a.2,by rw [delta,show rest (rep w m) n=_ from a.2,repeated];rfl⟩

theorem lifted {w : Tape} (g : charge w≠0) :
    charge (send 4 (rep w 5)).ones=weight w := by
  rw [Pulse.expand]
  have a := stack 4 (Pulse.profile w).write (Pulse.profile w).ones
  rw [a.1,if_neg (show (Pulse.profile w).write≠0 from g)]
  rfl

def cluster (c : Tape) (z r : Nat) := rep c (5*z+r)
def gain (c : Tape) (n : Nat) := weight (rest c n)
def residue (c : Tape) (n r : Nat) := charge (send 4 (rep (rest c n) r)).ones

theorem selected {c : Tape} {n : Nat} (h : quiet c n) (z r : Nat)
    (g : phase r * delta c n=2) :
    quiet (cluster c z r) n ∧ delta (cluster c z r) n=2 := by
  have a := multiply h (5*z+r)
  have f : phase (5*z+r)=phase r := by
    apply Fin.ext
    change (5*z+r)%5=r%5
    omega
  exact ⟨a.1,by rw [cluster,a.2.2,f,g]⟩

theorem transport {c : Tape} {n : Nat} (h : quiet c n) (z r : Nat)
    (g : delta c n≠0) :
    delta (cluster c z r) (n+1)=phase z*gain c n+residue c n r := by
  have u := (multiply h (5*z+r)).2.1
  let y := rest c n
  have shift : Action.act (rep y 5) [4]=[4] := by
    rw [Action.act,(group _ _).1];rfl
  have a := Fifo.Scale.copies ⟨shift,(rfl : below (rep y 5) [4]=(send 4 (rep y 5)).ones)⟩ z
  rw [delta,rest,Drift.flat.add,Action.below.append,cluster]
  change charge (below (rest (rep c (5*z+r)) n) [4])=_
  rw [u,rep.add,rep.mul,Action.below.product,a.1,a.2,charge_add,repeated]
  change phase z*charge (send 4 (rep (rest c n) 5)).ones+residue c n r=_
  rw [lifted g]
  rfl

def offset (c : Tape) (n r : Nat) :=
  1+residue c n r+phase ((n+1)/3)+angle (marker (n+1))

local instance : Std.Associative (α:=Digit) (·+·) := ⟨by decide⟩
local instance : Std.Commutative (α:=Digit) (·+·) := ⟨by decide⟩

theorem affine (x z r : Nat) {c : Tape} {n : Nat} (h : quiet c n)
    (g : phase r * delta c n=2) :
    target x (cluster c z r) n=phase x+phase z*gain c n+offset c n r := by
  have nz : delta c n≠0 := (show ∀i j : Digit,i*j=2 → j≠0 by decide) _ _ g
  have a := selected h z r g
  have d : (tail (cluster c z r) n).write=
      1+delta (cluster c z r) (n+1) := by
    rw [tail,a.2,send.cons]
    have k : Fifo.next (4+2) (marker (n+1))=1 := by
      rcases markerType (n+1) with e|e|e <;> rw [e] <;> rfl
    rw [k]
    exact Action.translate _ _
  rw [target,readout,d,transport h z r nz,offset,Drift.phase_sum]
  ac_rfl

theorem bit (x z r : Nat) {c : Tape} {n : Nat} (h : quiet c n)
    (g : phase r * delta c n=2) :
    let y := raw x (cluster c z r)
    (HiddenTile.Ivy.Fifo.line source y (stamp y (n+4))).head?=
      some (decide (phase x+phase z*gain c n+offset c n r=0)) := by
  have p := selected h z r g
  dsimp only
  rw [tip x p.1 p.2,affine _ _ _ h g]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance
