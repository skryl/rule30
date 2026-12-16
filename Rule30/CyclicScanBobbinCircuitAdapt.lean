import Rule30.CyclicScanBobbinCircuitGate

/-! Four copies of one conditional block of five zeros synthesize the ordinary single-residue Boolean carrier after eight neutral generations. This connects order comparators to the same gate library. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

namespace Adapter

variable {k : Nat} {w u : Tape} {b : Bool}

def zeros : Tape := [0,0,0,0,0]
def first : Tape := [4,4,4,4,4]
def midA : Tape := [3,4,3,4,3,4,3,4,3,4]
def midB : Tape := [2,3,2,3,2,3,2,3,2,3]
def a : Tape := [3,4,4,0,0,1,1,2,2,3]
def c : Tape := [2,3,4,0,1]
def d : Tape := [4,0,1,2,3]

def cap (k q : Nat) (w : Tape) :=
  lift k (List.replicate q 3) ++ w ++ lift k (List.replicate (5-q) 3)

theorem shift (h : Runs k w (if b then u else [])) (q : Nat) (v : Tape)
    (e : ∀z : Bool, send 0 (List.replicate q 3 ++ (if z then u else []) ++
      List.replicate (5-q) 3)=⟨0,if z then v else []⟩) :
    Runs (k+1) (cap k q w) (if b then v else []) :=
  (((delayed k _).append h).append (delayed k _)).chain (Runs.step (e b))

def x (k : Nat) (w : Tape) := cap (k+2) 0 (cap (k+1) 1 (cap k 4 w))
def y (k : Nat) (w : Tape) := cap (k+2) 1 (cap (k+1) 0 (cap k 4 w))
def z (k : Nat) (w : Tape) := cap (k+2) 3 (cap (k+1) 0 (cap k 4 w))

def lace (f : Tape → Tape) (u v w : Tape) :=
  f [3,1,0,3,3,1,0,0,3,3] ++ u ++ f [0,0,2] ++ v ++ f [0,0,0,0,3,3] ++ w ++
    f [3,4,1,0,0,0,0] ++ v ++ f [0,1,1,0,0,0,4,0,0,4,1,1,0,0,3,3]

def pattern (b : Bool) := lace id (if b then a else []) (if b then c else []) (if b then d else [])

set_option maxRecDepth 8000
set_option maxHeartbeats 10000000

theorem detect (b : Bool) : Runs 5 (pattern b) (pulse b) := by
  cases b <;> simp only [Runs] <;> decide +kernel

end Adapter

open Adapter

def adapt (k : Nat) (w : Tape) := lace (lift (k+3)) (x k w) (y k w) (z k w)

theorem adapted {k : Nat} {w : Tape} {b : Bool}
    (h : Runs k w (if b then [0,0,0,0,0] else [])) :
    Runs (k+8) (adapt k w) (pulse b) := by
  have a0 := shift h 4 first (by decide +kernel)
  have b0 := shift a0 0 midB (by decide +kernel)
  have p := shift (shift a0 1 midA (by decide +kernel)) 0 a (by decide +kernel)
  have q := shift b0 1 c (by decide +kernel)
  have r := shift b0 3 d (by decide +kernel)
  let f := delayed (k+3)
  have s : Runs (k+3) (adapt k w) (Adapter.pattern b) :=
    ((((((((f [3,1,0,3,3,1,0,0,3,3]).append p).append (f [0,0,2])).append q).append
      (f [0,0,0,0,3,3])).append r).append (f [3,4,1,0,0,0,0])).append q).append
        (f [0,1,1,0,0,0,4,0,0,4,1,1,0,0,3,3])
  exact s.chain (detect b)

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit
