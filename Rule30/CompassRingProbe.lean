import Rule30.CompassRingSensor
import Rule30.ForwardTrace

/-!
Given a known nonempty prefix, compare with the Ring row for exactly
that prefix. Its last digit changes by 2 when followed by a zero and
by −4 when followed by a one. All more distant digits contribute
multiples of 16. Two dates per prefix therefore suffice to distinguish
the two symbols and the end.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Sensor
open HeadPilot (q)
open Pulse (Word)

def band (n : Nat) (b : Bool) := 4*n+(if b then 2 else 1)

def date (n : Nat) (b : Bool) := tick (band n b)

theorem dates (n : Nat) : 1<date n false ∧ date n false<date n true ∧
    date n true<date (n+1) false := by
  unfold date
  exact ⟨by have := later (band n false);omega,
    order (by simp [band]),order (by simp [band];omega)⟩

private theorem sameHead (p : Word) {u v : Word} (a : u.head?=v.head?) :
    (p++u).head?=(p++v).head? := by
  cases p with
  | nil => exact a
  | cons => rfl

private theorem prepend (p : Word) {u v : Word} {d : Nat} (a : u.head?=v.head?)
    (e : body u=body v+d) : body (p++u)=body (p++v)+scale p.length*d := by
  induction p with
  | nil => simpa [scale]
  | cons b p ih =>
    rw [List.cons_append,List.cons_append,body,body,sameHead p a,ih,Nat.mul_add,
      List.length_cons,stepScale,show scale p.length*16*d=16*(scale p.length*d) by ac_rfl]
    omega

private theorem diff (b c : Bool) (v : Word) :
    ∃ m, body (b::c::v)=body [b]+2^(if c then 2 else 1)*(2*m+1) := by
  have : 198≤body (c::v) := large (by simp)
  cases c with
  | false =>
    refine ⟨4*body (false::v)-48,?_⟩
    rw [body,show body [b]=digit b none+16*12 by rfl]
    simp only [digit,List.head?_cons,List.head?_nil,Bool.false_eq_true,if_false,if_true]
    omega
  | true =>
    refine ⟨2*body (true::v)-25,?_⟩
    rw [body,show body [b]=digit b none+16*12 by rfl]
    simp only [digit,List.head?_cons,List.head?_nil,Bool.false_eq_true,if_false,if_true]
    omega

theorem response (p : Word) (b c : Bool) (v : Word) :
    Rightmost (code.row (p++b::c::v)) (code.row (p++[b])) (q.tap (band p.length c)) := by
  obtain ⟨m,d⟩ := diff b c v
  rw [encoded,encoded,row,row]
  apply change (m:=m)
  · rw [residue,residue,sameHead p (u:=b::c::v) (v:=[b]) rfl]
  have g := prepend p (u:=b::c::v) (v:=[b]) rfl d
  rw [launch,launch,g,show scale 0=1 by rfl,Nat.one_mul,Nat.one_mul,
    band,Nat.pow_add,scale,Nat.mul_assoc]
  omega

theorem witness (p : Word) (b c : Bool) (v : Word) :
    FirstAt (code.row (p++b::c::v)) (code.row (p++[b])) 15 (date p.length c) :=
  (response p b c v).firstAt (cross _)

def compareAt (z : Trace) (p : Word) (b c : Bool) :=
  z (date p.length c) != read (p++[b]) (date p.length c)

def successor (z : Trace) (p : Word) (b : Bool) : Option Bool :=
  if compareAt z p b false then some false
  else if compareAt z p b true then some true else none

theorem following (p : Word) (b : Bool) (v : Word) :
    successor (read (p++b::v)) p b=v.head? := by
  cases v with
  | nil => simp [successor,compareAt]
  | cons c v =>
    have g := witness p b c v
    have d : read (p++b::c::v) (date p.length c)≠read (p++[b]) (date p.length c) :=
      g.different
    cases c with
    | false => simp [successor,compareAt,d]
    | true =>
      have a : read (p++b::true::v) (date p.length false)=
          read (p++[b]) (date p.length false) := g.before _ (dates _).2.1
      simp [successor,compareAt,a,d]

end Rule30.Rotor.Front.Pair.Compass.Ring.Sensor
