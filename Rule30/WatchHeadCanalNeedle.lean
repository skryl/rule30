import Rule30.WatchHeadCanalForkVeto
import Rule30.CompassQueueBinaryPath
import Rule30.CompassBellApertureSevenSoundPortLive

/-! A direct 51-bit patch. Three input pins encode every word of
length at most two. The lower half-line is the untouched period-533
wall. There is no inverse steering or time parameter. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Needle
open Compass.Pulse (Word)

def program : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then [false,true] else []⟩
def target : Plan.Target :=
  ⟨program,⟨1,by change 1<2;decide⟩,2,by decide,by
    intro i
    change (if i.val=0 then [false,true] else ([] : Word)).length≤2
    split <;> simp⟩

inductive Case | empty | zero | one | pair (a b : Bool)
  deriving DecidableEq, Repr

open Case
def tape : Case → Word
  | .empty => []
  | .zero => [false]
  | .one => [true]
  | .pair a b => [a,b]
def seed (a b s : Bool) :=
  0x56064efbafa9c ^^^ (a.toNat<<<43) ^^^ (b.toNat<<<41) ^^^ (s.toNat<<<39)
def bits : Word → Nat
  | [] => seed false true true
  | [a] => seed a false true
  | a::b::_ => seed a b false
def code := encode (fun _ => 0) bits
def fuel (s : Case) := bits (tape s)
def start (s : Case) := lay 0 0 (fuel s)
def positive : Case → Bool
  | .pair a b => a || b
  | _ => false
def command : Case → Nat
  | .pair true false => 3
  | _ => 1
def contact : Case → Nat
  | .pair false true => 6
  | .pair true false => 118
  | .pair true true => 82
  | _ => 0
def ray : Case → Nat
  | .pair true false => 36
  | _ => 41

variable (s : Case)

theorem all (w : Word) (h : w.length≤2) : ∃s,tape s=w := by
  match w with
  | [] => exact ⟨.empty,rfl⟩
  | [false] => exact ⟨.zero,rfl⟩
  | [true] => exact ⟨.one,rfl⟩
  | [a,b] => exact ⟨.pair a b,rfl⟩
  | _::_::_::_ => simp at h

theorem placed : code.row (tape s)=start s := encoded _ _ _

theorem field : Fast.Top (start s) 1 (fuel s) := upper 0 0 _

theorem base : Lower (start s) 0 0 := lower 0 0 _

theorem wiring (a b r : Bool) :
    let z := lay 0 0 (seed a b r)
    flip z 44=lay 0 0 (seed (!a) b r) ∧
    flip z 42=lay 0 0 (seed a (!b) r) ∧
    flip z 40=lay 0 0 (seed a b (!r)) := by
  have e : seed a b r ^^^2^43=seed (!a) b r ∧
      seed a b r ^^^2^41=seed a (!b) r ∧ seed a b r ^^^2^39=seed a b (!r) := by
    cases a <;> cases b <;> cases r <;> decide +kernel
  exact ⟨(complement 0 0 _ 43).trans (congrArg _ e.1),
    (complement 0 0 _ 41).trans (congrArg _ e.2.1),
    (complement 0 0 _ 39).trans (congrArg _ e.2.2)⟩

theorem shorter (a : Bool) :
    flip (start (.pair a false)) 40=start (if a then .one else .zero) := by
  cases a
  · exact (wiring false false false).2.2
  exact (wiring true false false).2.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Needle
