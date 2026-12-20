import Rule30.GridRevisitVisitQuadPulseBeatMeetLoopInput

/-!
Every legal infinite program runs on its one installed row. At each instruction the whole current pulse count, the generated branch bit and the complete untouched next program suffix are physical observations.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Loop
open Ruler (frame)
open Three (western)

def input (f : Program) (h : Nat) := install h (code f 0)

def date (f : Program) : Nat → Nat
  | 0 => 0
  | j+1 => date f j+(f j).cost

def ray (f : Program) : Nat → Nat
  | 0 => 36
  | j+1 => ray f j+(f j).size

def value (f : Program) (h : Nat) : Nat → Nat
  | 0 => h
  | j+1 => (f j).act (value f h j)

def Legal (f : Program) (h : Nat) := ∀j,(f j).k≤value f h j

def At (x : Row) (f : Program) (h j : Nat) :=
  Machine (frame x (date f j)) (ray f j) (value f h j) (code f j)

def writeTime (f : Program) (j : Nat) := date f j+(96*(f j).k+40)

variable {f : Program} {h : Nat}

theorem orbit (l : Legal f h) (j : Nat) : At (input f h) f h j := by
  induction j with
  | zero => rw [At,date,Ruler.origin,ray,value];exact ready _ _
  | succ j ih =>
    rw [At,date,Ruler.add,ray,value]
    rw [At,open_code f j] at ih
    exact ih.step (l j)

theorem gate (l : Legal f h) (j : Nat) :
    western (frame (input f h) (writeTime f j)) (ray f j+30)=(f j).test (value f h j) := by
  have q := orbit l j
  rw [At,open_code f j] at q
  rw [writeTime,Ruler.add]
  exact q.gate (l j)

theorem diagnostic (l : Legal f h) (j : Nat) (z : Bool) :
    let y := force (frame (input f h) (writeTime f j)) (ray f j+30) z
    Machine (frame y (date f (j+1)-writeTime f j)) (ray f (j+1))
      ((f j).choose z) (code f (j+1)) := by
  have q := orbit l j
  rw [At,open_code f j] at q
  have t : date f (j+1)-writeTime f j=100+Mux.ticks (f j).lo (f j).hi := by
    rw [date,writeTime,Op.cost];omega
  dsimp only
  rw [t,writeTime,Ruler.add _ (date f j),ray]
  exact q.trial (l j) z

theorem increasing (f : Program) {j k : Nat} (l : j<k) :
    date f j<date f k ∧ ray f j<ray f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [date,ray]
    by_cases a : j=k
    · subst k;unfold Op.cost Op.size;omega
    have := ih (by omega)
    omega

end Quad.Pulse.Beat.Toggle.Meet.Lane.Loop

end Rule30.Grid.Revisit.Visit
