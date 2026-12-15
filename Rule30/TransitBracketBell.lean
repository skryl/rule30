import Rule30.TransitBracketWidth
import Rule30.CompassBellExample

/-!
Sharp examples at both Bell scales. The two-entry example attains
the least possible bracket width across fixed tables with a positive
payload. The four-entry example consumes a freshly written bit.
-/
namespace Rule30.Transit.Bracket.Chime
open Rotor.Front.Pair.Compass
open Pulse (Word)
open _root_.Rule30.Plan (Target)
open Bell (body terminal four)
open Queue.Filter (Mark)

variable {m p q z : Nat}

def two : Target where
  prog := ⟨2,by decide,fun _ => []⟩
  mark := ⟨0,by decide⟩
  width := 2
  expands := by decide
  fits := by intro;exact Nat.zero_le _

theorem encoded (t : Target) : 0<Bell.program t := by
  have h : Bell.format t≠[] := by simp [Bell.format,Quick.Priority.Timed.job]
  rw [Bell.program]
  cases g : Bell.format t with
  | nil => contradiction
  | cons a w => rw [Bell.number];omega

theorem installed (t : Target) {L : Nat}
    (h : (setup t (Bell.program t)).bracket m L) : 45760≤L := by
  have a := bound h
  rw [positive t (encoded t)] at a
  exact a

theorem pair : ¬Mark two [false,true] := by
  rintro ⟨t,a⟩
  cases t with
  | zero => have := a.2;contradiction
  | succ t =>
    cases t with
    | zero => exact absurd (congrArg Fin.val a.1) (by change ¬(1:Nat)=0;decide)
    | succ t =>
      exact Queue.silent (p:=two) (c:=CTS.next (CTS.next (CTS.initial two.prog [false,true])))
        rfl t a

theorem full (z : Nat) (h : m ∣ 64) : (setup two z).bracket m 45760 := by
  have age (a b : Bool) : (setup two z).age [a,b]=
      32*(top two z []+low true false a b+1)+1 := by
    change 32*(body two z 0 [a,b]+1)+1=_
    rw [score]
    rfl
  refine ⟨[false,false],[true,true],[false,true],Queue.Filter.zero_quiet two 2,⟨0,rfl,rfl⟩,
    pair,?_,?_,?_,(spaced two z).phase h _ _,(spaced two z).phase h _ _⟩ <;>
    rw [age,age] <;>
    simp only [show low true false false false=186 by rfl,
      show low true false true true=1602 by rfl,show low true false false true=1616 by rfl] <;>
    omega

theorem fixed (h : m ∣ 64) : (setup two 0).bracket m 25920 := by
  refine ⟨[],[true],[false],Queue.Filter.zero_quiet two 0,⟨0,rfl,rfl⟩,
    Queue.Filter.zero_quiet two 1,by decide,by decide,by decide,
    (spaced two 0).phase h _ _,(spaced two 0).phase h _ _⟩

theorem written (h : m ∣ 64) : (setup four 0).bracket m 26112 := by
  refine ⟨[],[true],[false],Queue.Filter.zero_quiet four 0,⟨1,rfl,rfl⟩,
    Queue.Filter.zero_quiet four 1,by decide,by decide,by decide,
    (spaced four 0).phase h _ _,(spaced four 0).phase h _ _⟩

theorem fullSpeed (h : m ∣ 64) (pos : 0<q) (right : q≤p) :
    (setup two (Bell.program two)).ray p q m ↔ p<45760*q :=
  Plan.threshold pos right (full _ h) (installed two)

theorem compactSpeed (h : m ∣ 64) (pos : 0<q) (right : q≤p) :
    (setup two 0).ray p q m ↔ p<25920*q :=
  Plan.threshold pos right (fixed h) bound

theorem writtenSpeed (h : m ∣ 64) (pos : 0<q) (right : q≤p) :
    (setup four 0).ray p q m ↔ p<26112*q :=
  Plan.threshold pos right (written h) bound

end Rule30.Transit.Bracket.Chime
