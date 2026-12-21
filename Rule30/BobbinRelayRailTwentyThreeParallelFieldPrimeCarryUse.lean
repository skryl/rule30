import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryReport

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048
/-!
After the first alarm the quotient parity and the remainder reappear
together arbitrarily many times. At every such visit the first tile
replaces the pulse count r by r plus the parity bit. The remaining tiles
rebalance the gain so the next two passes restore the live state.
-/

namespace Field.Pair.Prime.SixPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y : Tape} {n i j k l m r t : Nat} {b : Bool}

def visit (i j : Nat) := 240*(i/6)+336*(j+1)
def position (n i j : Nat) := n+240*(i/6)+480*(j+1)
def useTick (i j : Nat) := visit i j+12*(i%6)
def site (n i j : Nat) : Int := 12*↑(i%6:Nat)-↑n-144*(↑j+1)-1

theorem after (i j : Nat) :
    Slots.date i+30≤visit i j ∧ useTick i j≤Slots.date i+309+336*j := by
  have e := Slots.bound i
  unfold useTick visit
  omega

theorem location (n i j : Nat) :
    site n i j=↑(useTick i j)-↑(position n i j)-1 := by
  unfold site useTick position visit
  omega

theorem returned (hn : 2≤n) (h : AtPlate x n i false) (j : Nat) :
    AtPlate (steps x (visit i j)) (position n i j) (i%6) (parity (i/6)) := by
  have y (k : Nat) :
      AtPlate (steps x (240*(i/6)+336*k)) (n+240*(i/6)+480*k) (i%6) (parity (i/6)) := by
    induction k with
    | zero => exact divide hn h
    | succ k ih =>
      have p := spin (by omega) (spin (by omega) ih)
      rw [←steps_add,←steps_add,Bool.not_not] at p
      rw [show 240*(i/6)+336*(k+1)=240*(i/6)+336*k+168+168 by omega,
        show n+240*(i/6)+480*(k+1)=n+240*(i/6)+480*k+240+240 by omega]
      exact p
  exact y (j+1)

theorem generated (hn : 2≤n) (h : AtPlate x n i false) (j : Nat) :
    let count := i%6+(parity (i/6)).toNat
    let y := steps x (visit i j)
    Distance y (position n i j+14) count ∧
    Mark (steps y (12*count)) (position n i j+14) (mid (parity (i/6))) ∧
    drop y (position n i j+14)=tape body stock := by
  have p := returned hn h j
  exact write (by unfold position;omega) p.live (p.field.trans reload)

theorem ready (hn : 2≤n) (h : AtPlate x n i false) (j : Nat) :
    Mark (steps x (useTick i j)) (position n i j) (prolonged (!parity (i/6))) ∧
    drop (steps x (useTick i j)) (position n i j)=stock := by
  have p := returned hn h j
  have f := (pause (i:=i%6) (j:=0) p).field
  rw [←steps_add] at f
  refine ⟨?_,f⟩
  have v :
      AtPlate (steps x (240*(i/6)+336*j)) (n+240*(i/6)+480*j) (i%6) (parity (i/6)) := by
    cases j with
    | zero => exact divide hn h
    | succ j => exact returned hn h j
  have z := spin (by omega) (pause (i:=i%6) (j:=0) v)
  have u := (Weight.cross (reach _) (by omega) z.live (z.field.trans reload)).2
  rw [←steps_add,←steps_add,←steps_add,
    show 240*(i/6)+336*j+(12*(i%6)+(168+12*(0+14)))=useTick i j by unfold useTick visit;omega,
    show n+240*(i/6)+480*j+240+240=position n i j by unfold position;omega] at u
  exact u

end Field.Pair.Prime.SixPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
