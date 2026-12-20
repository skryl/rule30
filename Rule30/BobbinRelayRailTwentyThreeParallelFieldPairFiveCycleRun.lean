import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveCycle

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A common six-block collector and two passive corrections complete (0 1)(2 4 3). A fifth-state input removes the pulse. A state-two input creates it.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Five
open Link

variable {x s : Tape} {n : Nat} {j : Fin 5}

namespace Cycle

private theorem p69 : Works (digits "202001220") (digits "202021") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p70 : Works (digits "202021") (digits "1220") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p71 : Works (digits "202012202121") (digits "20020202") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p72 : Works (digits "20200212220") (digits "201220002") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p73 : Works (digits "201220002") (digits "2012202") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p74 : Works (digits "2012202") (digits "202121") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p75 : Works (digits "20200002122121") (digits "2012200002") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p76 : Works (digits "2012200002") (digits "201220002") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p77 : Works (digits "2020202") (digits "1222") [false] 1 := by
  apply Field.single
  decide +kernel

def phase : Digit → Bits
  | 0 => (true,true)
  | 1 => (true,false)
  | 2 => (false,false)
  | _ => (false,true)

def extra (i : Digit) := if i=4 then 4 else 5
def bridge := parse "000000"

theorem collect (i : Digit) :
    Works (mark i) (label (phase i)) bridge (extra i) := by
  intro x s n
  have h := (show ∀i : Digit,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by decide) i
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact p69.follow (p70.follow (Link.e2.follow
      (Link.e26.follow (Link.e16.follow Link.e37))))
  · exact p71.follow (Link.e19.follow (Link.e39.follow
      (Link.e6.follow (Link.e26.follow Link.e17))))
  · exact p72.follow (p73.follow (p74.follow
      (Link.e35.follow (Link.e2.follow Link.e26))))
  · exact p75.follow (p76.follow (p73.follow
      (p74.follow (Link.e35.follow Link.e2))))
  · exact p77.follow (Link.e5.follow (Link.e24.follow
      (Link.e14.follow (Link.e35.follow Link.e2))))

def finalParts : List Meter.Part := [.u1,.u2]
def body := bridge ++ Meter.instruction finalParts

theorem complete (j : Digit) :
    Works (mark (turn j)) (label (pair (cycle j))) body (24+count (cycle j)) := by
  have e : ∀j : Digit, extra (turn j)+Meter.pulses finalParts (phase (turn j))=24+count (cycle j) ∧
      Meter.shift finalParts (phase (turn j))=pair (cycle j) := by decide +kernel
  rw [←(e j).1,←(e j).2]
  intro x s n
  exact Works.follow (collect _) (Meter.certified _ _)

def load (s : Tape) := head (prefixTape body (reserve 24 s))

theorem run (hn : 2≤n) (h : State x n j) (d : drop x n=load s) :
    State (steps x 432) (n+660) (cycle j) ∧ drop (steps x 432) (n+660)=s := by
  rw [load] at d
  obtain ⟨f,e⟩ := extract hn h d
  rw [show 432=144+288 from rfl,steps_add]
  exact settle (complete j) (by omega) f e

end Cycle

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
