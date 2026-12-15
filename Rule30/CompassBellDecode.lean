import Rule30.CompassBellGain

/-!
At a launch the normalized width is the current base-64 word.
Its first prefix of high digits ending at residue twelve modulo
thirteen is the terminal. The payload is recovered even if its
written length is unknown.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Bell
open Pulse (Word)
open Plan (Target)

def endData (n : Nat) : Nat × Nat :=
  if h : n=0 ∨ (n+1)%13=0 then (0,(n-12)/26)
  else let a := endData (n/64); (a.1+1,a.2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def read (j n : Nat) : Word :=
  if h : n=0 ∨ (n+1)%13=0 then []
  else
    let c := unit j*(n+1)%13
    decide (c=1 ∨ c=3) :: read (j+1) (n/64)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

variable (p : Target) (z j : Nat) (b : Bool) (w : Word)

theorem dataStep :
    body p z j (b::w)/64=body p z (j+1) w := by
  rw [body,digit];omega

theorem liveBody :
    ¬(body p z j (b::w)=0 ∨ (body p z j (b::w)+1)%13=0) := by
  have a := (shape p z j (b::w)).1
  rw [terminal] at a
  have e := residue p z j (b::w)
  rw [launch,Nat.mul_mod,List.head?_cons] at e
  rintro (g|g)
  · omega
  rw [g,Nat.mul_zero] at e
  cases v : armed p j <;> cases b <;> simp [v,label] at e

theorem boundary : endData (body p z j w)=(w.length,z) := by
  induction w generalizing j with
  | nil =>
    rw [body,terminal,endData,dif_pos (by omega),List.length_nil]
    congr;omega
  | cons a u ih =>
    rw [endData,dif_neg (liveBody p z j a u),dataStep,ih,List.length_cons]

theorem recovered : read j (body p z j w)=w := by
  induction w generalizing j with
  | nil => rw [body,terminal,read,dif_pos (by omega)]
  | cons a u ih =>
    have r := residue p z j (a::u)
    rw [launch,List.head?_cons] at r
    rw [read,dif_neg (liveBody p z j a u)]
    dsimp only
    rw [r,dataStep,ih]
    cases armed p j <;> cases a <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Bell
