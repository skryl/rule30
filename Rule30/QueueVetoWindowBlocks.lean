import Rule30.QueueVetoDualSynthesis
import Rule30.QueueVetoConvoyResult

/-! Four-source-symbol blocks of a single marked tag program.
Before the marked phase the compiler consumes each in 16 commands.
The ordinary outputs are the payloads written by those commands. -/
namespace Rule30.QueueVeto.Window
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
open Parity (total odd bit)
set_option maxRecDepth 8192

def yes : Word := [true,false,false,false]
def no : Word := [false,false,false,true]
def zeros (n : Nat) := List.replicate n false

def rule (i : Nat) : Word := match i with
  | 1 => yes
  | 2 => [false]
  | 3 => no
  | _ => []

def tag : Plan.Target where
  prog := ⟨4,by decide,fun i => rule i.val⟩
  mark := ⟨0,by decide⟩
  width := 4
  expands := by decide
  fits := by
    change ∀i : Fin 4,(rule i.val).length≤4
    decide

def program := (Siren.target tag).prog
def block (u : Word) := packet tag 0 (plain u)

inductive Tile where
  | blank | one | low | recur

abbrev Tiles := List Tile

def text : Tile → Word
  | .blank => zeros 4
  | .one => [false,true,false,false]
  | .low => [false,false,true,false]
  | .recur => no

def reply : Tile → Word
  | .blank => []
  | .one => yes
  | .low => [false]
  | .recur => no

def read (u : Tiles) := u.flatMap text
def emit (u : Tiles) := u.flatMap reply

theorem join (u v : Word) : plain (u++v)=plain u++plain v := List.map_append

theorem four (a b c d : Bool) (v : Tape) :
    after (packet tag 0 (some a::some b::some c::some d::v)) 16=packet tag 0
      (v++Siren.active tag 0 a++Siren.active tag 1 b++
        Siren.active tag 2 c++Siren.active tag 3 d) := by
  rw [show 16=4+(4+(4+4)) by rfl,Siren.add,Siren.cycle,List.cons_append,
    List.cons_append,List.cons_append,Siren.add,Siren.cycle,List.cons_append,
    List.cons_append,Siren.add,Siren.cycle,List.cons_append,Siren.cycle]
  rfl

theorem one (a : Tile) (v : Word) :
    after (block (text a++v)) 16=block (v++reply a) := by
  rw [block,block,join,join]
  cases a
  all_goals
    simp only [text,zeros,plain,no,List.replicate_succ,List.replicate_zero,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append]
    rw [four]
    simp only [Siren.active,reply,plain,List.append_nil,List.append_assoc]
    rfl

theorem group (u : Tiles) (v : Word) :
    after (block (read u++v)) (16*u.length)=block (v++emit u) := by
  induction u generalizing v with
  | nil => simp [read,emit,Siren.after,iterateSource]
  | cons a u ih =>
    rw [show read (a::u)=text a++read u from rfl,
      show emit (a::u)=reply a++emit u from rfl,List.append_assoc,List.length_cons,
      Nat.mul_succ,Nat.add_comm (16*u.length),Siren.add,one,List.append_assoc,
      ih,List.append_assoc]

theorem sweep (u : Tiles) : after (block (read u)) (16*u.length)=block (emit u) := by
  simpa using group u []

theorem length (u : Tiles) : (read u).length=4*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [show read (a::u)=text a++read u from rfl,List.length_append,List.length_cons,ih]
    have e : (text a).length=4 := by cases a <;> rfl
    omega

end Rule30.QueueVeto.Window
