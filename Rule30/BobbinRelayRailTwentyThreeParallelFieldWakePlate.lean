import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakePin

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One twenty-ray record followed by five fourteen-ray records. All
ninety rays are passive under the pulse. They transmit the first
high pin as a low register at the exit. Forcing the pin high early
in the diagnostic orbit triggers exactly that same launch.
-/

namespace Field.Wake
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat}

def finish := [false,false,false,false,false]
def plate := true::finish

private theorem b : Works (register true) (register true) [true] 1 := by
  apply single
  decide +kernel

private theorem a : Works (register true) (register false) [false] 1 := by
  apply single
  decide +kernel

private theorem head : Works (register false) (digits "202121") [false] 1 := by
  apply single
  decide +kernel

private theorem middle : Works (digits "202121") (mid true) [false] 1 := by
  apply single
  decide +kernel

private theorem back : Works (mid true) (register true) [false] 0 := by
  apply single
  decide +kernel

private theorem early : Works (mid false) (digits "20020200") [false] 1 := by
  apply single
  decide +kernel

private theorem fast : Works (digits "20020200") (digits "202121") [false] 1 := by
  apply single
  decide +kernel

theorem standard : Works (register true) (register false) plate 5 :=
  b.follow (a.follow (head.follow (middle.follow (back.follow a))))

theorem alternate (z : Bool) : Works (mid z) (register z) finish (5-delay z) := by
  cases z
  · exact early.follow (fast.follow (middle.follow (back.follow a)))
  · exact back.follow (a.follow (head.follow (middle.follow back)))

variable {z : Bool}

theorem altered (hn : 2≤n) (h : Future x n (incoming z)) (d : drop x n=prefixTape plate s) :
    Running (steps (set x n (!z)) 51) (n+90) 0 z ∧
    drop (steps (set x n (!z)) 51) (n+90)=fillTrace (stack 5) s := by
  obtain ⟨p,t⟩ := trial (s:=prefixTape finish s) hn h d
  rw [shiftStock] at t
  obtain ⟨g,e⟩ := packet (alternate z) (by omega) p t
  have v := endStock t
  have l : n+20+width finish=n+90 := by rw [Nat.add_assoc];rfl
  rw [l] at g e v
  have a : 51=12*delay z-9+12*(5-delay z) := by cases z <;> rfl
  rw [a,steps_add]
  refine ⟨⟨rfl,e⟩,?_⟩
  rw [Repeat.before,show trace _ _ _=_ from g,v,←fill_append]
  cases z <;> rfl

theorem ordinary (hn : 2≤n) (h : Running x n i true) (d : drop x n=prefixTape plate s) :
    Running (steps x 60) (n+90) i false ∧
    drop (steps x 60) (n+90)=fillTrace (stack 5) s := by
  have g : Running x (n+90) (5+i) false := by
    rw [Nat.add_comm 5 i]
    exact elapsed standard hn h d
  refine ⟨g.delay,?_⟩
  have e : trace (steps x 60) (n+90) 60=stack 5 := g.pulses.split.1
  have t : drop x (n+90)=s := endStock d
  rw [Repeat.before,e,t]

end Field.Wake

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
