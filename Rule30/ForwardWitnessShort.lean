import Rule30.ForwardWitnessLong

/-!
A short leg always starts with the witness at the full new width.
Return at speed 32 while the pilot holds or reloads. The first
physical visit to site zero completes this transfer.
-/
namespace Rule30.ForwardWitness
open Rotor.Front.Pair.Compass
open Queue (budget)
open ForwardRhythm (width unit eight)
open ForwardLocal (rate)

def shortLength (d n : Nat) := budget d (2*unit n)

def shortA (m : Mode) (w : Int) (t : Nat) :=
  if m=.free then (32:Int)*t else w

def shortB (w : Int) (t : Nat) := w-32*t

theorem shortLength_eq (d n : Nat) : 32*(shortLength d n:Int)=width d (n+1) := by
  rw [shortLength,width,eight,rate _ 8,rate _ 2]
  omega

theorem shortBase (m : Mode) (w : Int) :
    shortA (turn m) w 0=a (turn m) w ∧ shortB w 0=b (turn m) w := by
  cases m <;> simp [shortA,shortB,turn,a,b]

theorem shortMove (m : Mode) (w : Int) (t : Nat) :
    shortA m w (t+1)-shortA m w t=(if m=.free then 32 else 0) ∧
    shortB w (t+1)-shortB w t= -32 := by
  unfold shortA shortB
  split <;> omega

theorem shortFinal (d n : Nat) (m : Mode) :
    let t := shortLength d n
    let w := width d (n+1)
    First (fun u => site (shortB w u)=0) t ∧
      shortA m w t=a .low w ∧ shortB w t=b .low w := by
  have k := shortLength_eq d n
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold site shortB;omega
  · intro u h;unfold site shortB;omega
  cases m <;> simp [shortA,shortB,a,b] <;> omega

theorem turn_hold (m : Mode) (t : Nat) : turn (hold m t)=turn m := by
  cases m <;> simp [hold,turn] <;> split <;> decide

end Rule30.ForwardWitness
