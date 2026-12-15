import Rule30.WatchHeadCanalNeedleResult

/-! Fifteen short tapes on a forty-cell field. Each input bit has
a disjoint set of pins. Unused input bits default to zero and the
two length flags depend on length alone. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
open Compass.Pulse (Word)

def program : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then [true,false] else []⟩
def target : Plan.Target :=
  ⟨program,⟨1,by change 1<2;decide⟩,2,by decide,by
    intro i
    change (if i.val=0 then [true,false] else ([] : Word)).length≤2
    split <;> simp⟩

inductive Case | empty | one (a : Bool) | pair (a b : Bool) | triple (a b c : Bool)
  deriving DecidableEq, Repr

def tape : Case → Word
  | .empty => []
  | .one a => [a]
  | .pair a b => [a,b]
  | .triple a b c => [a,b,c]

def A : Nat := 0x280400280
def B : Nat := 0x120244000
def C : Nat := 0x7c55080000
def U : Nat := 0x6080000
def V : Nat := 0x128000
def seed (a b c u v : Bool) :=
  0xd3150a869c ^^^ ((!a).toNat*A) ^^^ (b.toNat*B) ^^^ ((!c).toNat*C) ^^^
    (u.toNat*U) ^^^ (v.toNat*V)
def bits : Word → Nat
  | [] => seed false false false true true
  | [a] => seed a false false false true
  | [a,b] => seed a b false true false
  | a::b::c::_ => seed a b c false false
def code := encode (fun _ => 0) bits
def fuel (s : Case) := bits (tape s)
def start (s : Case) := lay 0 0 (fuel s)
def positive : Case → Bool
  | .empty => false
  | .one a => a
  | .pair _ b => b
  | .triple a b c => a || b || c
def command : Case → Nat
  | .triple _ false _ => 3
  | _ => 1
def contact : Case → Nat
  | .one true => 17
  | .pair false true | .triple false true _ => 3
  | .pair true true => 33
  | .triple false false true => 77
  | .triple true false false => 83
  | .triple true false true => 331
  | .triple true true _ => 65
  | _ => 0
def ray : Case → Nat
  | .triple _ false _ => 29
  | _ => 32
def mixed (c : Bool) := Case.triple true false c
def loop : Case := .pair true false

variable (s : Case)

theorem all (w : Word) (h : w.length≤3) : ∃s,tape s=w := by
  match w with
  | [] => exact ⟨.empty,rfl⟩
  | [a] => exact ⟨.one a,rfl⟩
  | [a,b] => exact ⟨.pair a b,rfl⟩
  | [a,b,c] => exact ⟨.triple a b c,rfl⟩
  | _::_::_::_::_ => simp at h

theorem placed : code.row (tape s)=start s := encoded _ _ _
theorem field : Fast.Top (start s) 1 (fuel s) := upper 0 0 _
theorem base : Lower (start s) 0 0 := lower 0 0 _

theorem disjoint :
    A &&& (B ||| C ||| U ||| V)=0 ∧ B &&& (C ||| U ||| V)=0 ∧
    A.testBit 33=true ∧ B.testBit 32=true ∧ C.testBit 30=true ∧
    U &&& V=0 ∧ V &&& C=0 := by decide +kernel

theorem wiring (a b c u v : Bool) :
    seed (!a) b c u v=seed a b c u v ^^^ A ∧
    seed a (!b) c u v=seed a b c u v ^^^ B ∧
    seed a b (!c) u v=seed a b c u v ^^^ C ∧
    seed a b c (!u) v=seed a b c u v ^^^ U ∧
    seed a b c u (!v)=seed a b c u v ^^^ V := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> decide +kernel

theorem pins (a b c u v : Bool) :
    let x := lay 0 0 (seed a b c u v)
    x 34=a ∧ x 33=(!b) ∧ x 31=(!c) ∧ x 26=u ∧ x 16=(!v) := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
