import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairBeatWire

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The last three ticks write a selected Toffoli result. The active-high variant supports an intervention on the single generated cell with all other cells untouched.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Port
open Rule30.Grid.Revisit.Visit.Quad.Pulse

variable {x s : Tape} {n i j : Nat} {a b d c z : Bool}

def answer (a b d c : Bool) := c ^^ (b && !(a ^^ d))

def Output (x : Tape) (n : Nat) (a b d c : Bool) :=
  x n=a ∧ x (n+1)=b ∧ x (n+2)=(a ^^ d) ∧ x (n+3)=answer a b d c

theorem Wire.output (h : Wire x n a b d c a) :
    Output (steps x 3) n a b d c := by
  have t := h.arrive
  rw [Output,←Nat.add_zero n,t 0 (by decide),Nat.add_zero,
    t 1 (by decide),t 2 (by decide),t 3 (by decide)]
  cases a <;> cases b <;> cases d <;> cases c <;> decide +kernel

theorem Wire.control (h : Wire x n a b true c z) :
    steps x 3 (n+3)=(c ^^ (b && z)) := by
  rw [h.arrive 3 (by decide)]
  cases a <;> cases b <;> cases c <;> cases z <;> decide +kernel

theorem State.gate (hn : 2≤n) (h : State x n i b d c) (l : j≤i) :
    let a := decide (j<i)
    steps x (96*j+18) (n+20)=a ∧
    Output (steps x (96*j+21)) (n+20) a b d c := by
  have u := (h.visit l).wire hn
  dsimp only at u
  simp only [show 0<i-j ↔ j<i by omega] at u
  rw [←steps_add] at u
  refine ⟨u.pin,?_⟩
  rw [show 96*j+21=96*j+18+3 by omega,steps_add]
  exact u.output

theorem State.control (hn : 2≤n) (h : State x n i b true c) (l : j≤i) (z : Bool) :
    steps (RingScan.replace (steps x (96*j+18)) (n+20) z) 3 (n+23)=(c ^^ (b && z)) := by
  have u := (h.visit l).wire hn
  dsimp only at u
  rw [←steps_add] at u
  exact (u.assign (by omega) z).control

theorem State.raw (hn : 2≤n) (h : State x n i b d c) (l : j≤i) :
    let y := row x
    let a := decide (j<i)
    let t := 96*j+21
    let r : Int := 96*(j:Int)-n
    Rule30.run y (96*j+18) (r-2)=a ∧
    Rule30.run y t (r+1)=a ∧ Rule30.run y t r=b ∧
    Rule30.run y t (r-1)=(a ^^ d) ∧ Rule30.run y t (r-2)=answer a b d c := by
  obtain ⟨f,v⟩ := h.gate hn l
  unfold Output at v
  have e := And.intro f v
  simp only [←run_eq,atTime,Cascade.frame,Int.zero_add] at e
  dsimp only
  rw [show (↑(96*j+18:Nat)-↑(n+20:Nat):Int)=96*↑j-↑n-2 by omega,
    show (↑(96*j+21:Nat)-↑(n+20:Nat):Int)=96*↑j-↑n+1 by omega,
    show (↑(96*j+21:Nat)-↑(n+20+1:Nat):Int)=96*↑j-↑n by omega,
    show (↑(96*j+21:Nat)-↑(n+20+2:Nat):Int)=96*↑j-↑n-1 by omega,
    show (↑(96*j+21:Nat)-↑(n+20+3:Nat):Int)=96*↑j-↑n-2 by omega] at e
  exact e

end Port

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
