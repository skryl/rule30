import Rule30.ComplexityCorrectLabel

/-!
An arbitrary table of returning five-state markers can drive the
countdown compiler. Each label gets its own nonnegative count correction
and the two-valued control can select any subset of the labels.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048
namespace Weight.Correction
open Five (Digit Map)
variable {x s : Tape} {n i : Nat} {a : Digit}

variable (d : Digit → Nat) (test : Digit → Bool)

def report : Map := fun j => if test j then 3 else 1

def ticks := 12*costLabel d (report test)+60
def width := spanLabel d (report test)+90
def load (tail : Tape) := tape (fields d (report test))
  (reserve (costLabel d (report test)) (tape Six.back (reserve 5 tail)))

theorem close (a : Digit) :
    Trio.Panel (pattern (report test a)) (register (test a)) (tape Six.back) 90 5 := by
  unfold report
  cases test a
  · exact Six.end_ok 1
  · exact Six.end_ok 0

theorem apply (hn : 2≤n) (h : State x n i a) (l : drop x n=load d test s) :
    Running (steps x (ticks d test)) (n+width d test) (i+d a) (test a) ∧
      drop (steps x (ticks d test)) (n+width d test)=s := by
  have g := labelled d (report test) a
  obtain ⟨p,q⟩ := move (r:=i+d a) g hn h l (by omega)
  obtain ⟨r,y,z⟩ := Six.carry (close test a) (by omega) p.pulses p.marker q
  rw [ticks,width,←Nat.add_assoc,steps_add]
  exact ⟨⟨r,y⟩,z⟩

end Weight.Correction
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
