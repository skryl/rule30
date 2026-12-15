import Rule30.CompassBellCrestSeries
import Rule30.CompassBellCrestRiseSeparate

/-!
A sparse 14-phase program. U and D carry signed steps, and E
is a delimiter occupying two slots. At a nonzero phase offset
modulo seven, no surviving token can act twice.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
open Pulse (Word)
open Plan (Target erase)
open Aligned (colours roots after)

abbrev Letter := Option Bool
abbrev Tape := List Letter

def U : Letter := some true
def D : Letter := some false
def E : Letter := none

def token : Letter → Word
  | some b => [b,!b,false,false,false,false,false]
  | none => [false,false,false,true,false,false,false] ++ List.replicate 7 false

def feed (u : Tape) := u.flatMap token

def copies : Fin 14 → Tape
  | ⟨0,_⟩ => [U,U]
  | ⟨1,_⟩ => [D,D,D]
  | ⟨3,_⟩ => [E]
  | ⟨7,_⟩ => [U,U,U]
  | ⟨8,_⟩ => [D,D]
  | _ => []

def target : Target where
  prog := ⟨14,by decide,fun i => feed (copies i)⟩
  mark := ⟨10,by decide⟩
  width := 21
  expands := by decide
  fits := by decide

abbrev Phase := target.Phase
def phase (p : Bool) : Phase := if p then ⟨7,by decide⟩ else ⟨0,by decide⟩
def tailAt (q : Phase) (x : Letter) : Phase := Aligned.shift target q (token x).length
def atOne (q : Phase) (x : Letter) : Phase :=
  Aligned.shift target q (if x=U then 0 else if x=D then 1 else 3)

def finalPhase : Phase → Tape → Phase
  | q,[] => q
  | q,x::u => finalPhase (tailAt q x) u

def hits : Phase → Tape → List Phase
  | _,[] => []
  | q,x::u => atOne q x::hits (tailAt q x) u

def writes (qs : List Phase) := qs.flatMap copies
def markers (qs : List Phase) := qs.filter (fun q => q.val%7==3)
def output (q : Phase) (u : Tape) := writes (hits q u)
def No (q : Phase) (u : Tape) := target.mark∉hits q u
def Matches (s : target.Frame) (q : Phase) (u : Tape) :=
  s.q=q ∧ erase s.cells=feed u

theorem written (qs : List Phase) : qs.flatMap target.prog.rules=feed (writes qs) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons,ih,show writes (q::qs)=copies q++writes qs from rfl,feed,feed,
      List.flatMap_append];rfl

theorem one (q : Phase) (x : Letter) :
    colours target q (token x)=[atOne q x] := by
  rcases x with _|(_|_) <;> revert q <;> decide +kernel

theorem read (q : Phase) (u : Tape) : colours target q (feed u)=hits q u := by
  induction u generalizing q with
  | nil => rfl
  | cons x u ih =>
    rw [show feed (x::u)=token x++feed u from rfl,Aligned.split,one,ih];rfl

theorem ending (q : Phase) (u : Tape) :
    Aligned.shift target q (feed u).length=finalPhase q u := by
  induction u generalizing q with
  | nil => exact Aligned.still _ _ _ (Nat.zero_mod _)
  | cons x u ih =>
    rw [show feed (x::u)=token x++feed u from rfl,List.length_append,finalPhase,←ih]
    apply Fin.ext
    simp only [tailAt,Aligned.shift,Nat.add_assoc,Nat.mod_add_mod]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
