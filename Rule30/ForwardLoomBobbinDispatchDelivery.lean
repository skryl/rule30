import Rule30.ForwardLoomBobbinDispatchPath

namespace Rule30.ForwardLoom.Bobbin.Dispatch
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Quad.Glider.Courier
open Cable
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue

/-! The alignment only uses the number of physical instructions. -/

def tempo (n : Nat) := contact n+4
def start (n : Nat) :=
  Oscillator.pin (tempo n)+3-↑(contact n)+48*↑n

structure Timed (x : Row) (T i : Nat) (j : Int) (q : Bool) (ops : List Op) : Prop where
  ready : Ready T (frame x i) j q ops
  time : T=i+contact ops.length+4
  place : endpoint j ops.length+1+↑(i+contact ops.length:Nat)=Ferry.port T 0 0

def Correct (T : Nat) (x : Row) (b : Bool) :=
  Oscillator.calibrated x T ∧ run x T (Oscillator.pin T)=b

variable {T i : Nat} {x : Row} {j : Int} {q : Bool} {ops : List Op}

theorem Timed.pin (h : Timed x T i j q ops) :
    let t := i+contact ops.length
    let p := Ferry.port T 0 0
    Ferry.Below (run x t) (Ferry.pad T 0 0) p ∧ run x t p=result q ops := by
  have a := h.ready.arrival
  dsimp only at a ⊢
  rw [←Ruler.add] at a
  have e := h.place
  constructor
  · intro k l
    have z := a.1 (k-↑(i+contact ops.length:Nat)) (by omega)
    rw [frame,Int.sub_add_cancel,surface,
      show k-↑(i+contact ops.length:Nat)-endpoint j ops.length-1+Ferry.port T 0 0=k by omega] at z
    exact z
  have b := a.2
  rwa [frame,e] at b

theorem Timed.correct (h : Timed x T i j q ops) : Correct T x (result q ops) := by
  obtain ⟨u,v⟩ := h.pin
  have a := Ferry.pass u
  rw [v] at a
  unfold Dual.Guard.Pass at a
  rw [←run_add,show i+contact ops.length+(Ferry.duration 0+0)=T from h.time.symm] at a
  exact a

theorem Timed.follow (pre : List Op) (h : Timed x T i j q (pre++ops)) :
    Timed x T (i+33*pre.length) (endpoint j pre.length) (result q pre) ops := by
  have a := h.time
  have b := h.place
  rw [List.length_append] at a b
  unfold contact at a b
  unfold endpoint at b
  constructor
  · rw [Ruler.add]
    exact h.ready.follow pre
  · unfold contact;omega
  unfold contact endpoint;omega

theorem onTime (h : Ready (tempo ops.length) x (start ops.length) q ops) :
    Timed x (tempo ops.length) 0 (start ops.length) q ops := by
  constructor
  · rwa [Ruler.origin]
  · unfold tempo;omega
  unfold endpoint start Ferry.port Ferry.target
  omega

end Rule30.ForwardLoom.Bobbin.Dispatch
