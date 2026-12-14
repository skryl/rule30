import Rule30.CompassDuetOrder

/-!
Each command is certified by the fixed Duet event detector. After
six commands the same comparison starts again at X+2. Neither
the sequence number nor the expected order enters the detector.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Radix (Program)
open Ruler (frame)

def track (b : Bool) (p : Program) (x i : Nat) :=
  order b p (x+2*(i/6)) (i%6)

def date (b : Bool) (p : Program) (x i : Nat) :=
  (device b).span (track b p x 0) (track b p x i)

def race (b : Bool) (p : Program) (x : Nat) :=
  Chime.code.row (Chime.input (Gray.state (baseAt p x+2)) (header b))

theorem arranged (b : Bool) (p : Program) (x : Nat) :
    race b p x=(device b).row (track b p x 0) := by
  rw [race,Chime.prepare,Gray.rankAt];rfl

theorem next (b : Bool) (p : Program) (x i : Nat) :
    track b p x (i+1)=order b p (x+2*(i/6)) (i%6+1) := by
  rw [track]
  by_cases e : i%6=5
  · rw [e,show (i+1)%6=0 by omega,show x+2*((i+1)/6)=x+2*(i/6)+2 by omega]
    rfl
  rw [show (i+1)%6=i%6+1 by omega,show (i+1)/6=i/6 by omega]

theorem runOrder {p : Program} {x : Nat} (h : (upper p x).testBit 0=false)
    (b : Bool) (i : Nat) :
    (device b).fires (track b p x i) (track b p x (i+1)) := by
  have f := (device b).certified (matched h (i/6)).1 (i:=i%6) (by omega)
  rw [mode] at f
  rw [next];exact f

theorem onTrack {p : Program} {x : Nat} (h : (upper p x).testBit 0=false)
    (b : Bool) (i : Nat) :
    i≤date b p x i ∧
      frame (race b p x) (date b p x i)=(device b).row (track b p x i) ∧
      Chime.phase (track b p x 0)≤Chime.phase (track b p x i) := by
  have u : track b p x 0+i≤track b p x i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => have := (runOrder h b i).1;omega
  have g := Chime.monotone (show track b p x 0≤track b p x i by omega)
  have f := Nat.le_mul_of_pos_left (Chime.phase (track b p x i)-Chime.phase (track b p x 0))
    ((device b).e.positive (device b).i)
  change _≤date b p x i at f
  rw [arranged]
  exact ⟨by omega,(device b).continuous (by omega),by omega⟩

theorem ticks {p : Program} {x : Nat} (h : (upper p x).testBit 0=false)
    (b : Bool) (i : Nat) :
    date b p x (i+1)=date b p x i+(device b).span (track b p x i) (track b p x (i+1)) := by
  have u := (onTrack h b i).2.2
  have v := Chime.monotone (Nat.le_of_lt (runOrder h b i).1)
  rw [date,date,Radix.Panel.span,Radix.Panel.span,Radix.Panel.span,←Nat.mul_add]
  apply congrArg ((device b).P*·)
  omega

theorem raceReturns {p : Program} {x : Nat} (h : (upper p x).testBit 0=false)
    (b : Bool) (i t : Nat) :
    returns (race b p x) i t ↔ t=date b p x i := by
  induction i generalizing t with
  | zero => rw [returns,date,Radix.Panel.span,Nat.sub_self,Nat.mul_zero]
  | succ i ih =>
    rw [returns,ticks h]
    constructor
    · rintro ⟨r,s,u,v,e⟩
      have f := (ih r).mp u
      rw [f,(onTrack h b i).2.1,event,detected,(runOrder h b i).2] at v
      rw [e,f,of_decide_eq_true v]
    intro e
    refine ⟨_,_,(ih _).mpr rfl,?_,e⟩
    rw [(onTrack h b i).2.1,event,detected,(runOrder h b i).2,decide_eq_true rfl]

end Rule30.Rotor.Front.Pair.Compass.Duet
