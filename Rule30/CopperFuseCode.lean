import Rule30.CopperFlagResult

/-! The Flag rules generate a full pair of leading logical operands.
A data bit selects one of two writing prefixes. An independent bit
selects the long extension. -/
namespace Rule30.Copper.Fuse
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Flag (program cfg mark carries detected cell blank emit pad boot lead carrier data rep)
open Duo (active negative)
def next (i : Fin 7) : Fin 7 := ⟨(i.val+1)%7,by omega⟩
def script : Fin 7 → Word → Fin 7 × Word
  | i,[] => (i,[])
  | i,b::u =>
    let p := script (next i) u
    (p.1,(if b then program.rules i else [])++p.2)

theorem process (i : Fin 7) (u v : Word) :
    iterateSource CTS.next (cfg i (u++v)) u.length =
      cfg (script i u).1 (v++(script i u).2) := by
  induction u generalizing i v with
  | nil => simp [script,iterateSource]
  | cons b u ih =>
    let r := if b then program.rules i else []
    have e : CTS.next (cfg i (b::u++v))=cfg (next i) (u++(v++r)) := by
      cases b <;> simp [CTS.next,cfg,next,r,program,List.append_assoc]
    rw [List.length_cons,iterateSource,e,ih,List.append_assoc,script]

def word (x : Nat) : Word := List.ofFn fun i : Fin 7 => x.testBit i.val
def initial (b : Bool) : Word := if b then
  word 68++word 0++word 1++word 1++word 0++word 0++word 0++word 0++word 0++word 0
  else
  word 36++word 32++word 32++word 32++word 32++word 4++word 2++word 36++word 64++word 0

def leftWord (a : Bool) : Word := a::[false,false,false,false,false,true,false,false,false,true,true,true,true,false,true,true,false]
def rightWord (a : Bool) : Word := [a,true,true,false]++cell++cell
def record (a b : Bool) := if b then rightWord a else leftWord a
def payload (n : Nat) (a b : Bool) := record a b++data n
def extension (n : Nat) (a : Bool) := Flag.extension (n+2) a
def stem (n : Nat) (b : Bool) := initial b++rep emit n++pad
def input (n : Nat) (a b : Bool) := stem n b++extension n a
def stage (n : Nat) := 70+7*n+4
def pass (n : Nat) := 18+7*n
def count (n : Nat) := stage n+pass n
def stop (n : Nat) := count n+pass n
def current (n : Nat) (a b : Bool) := state program (input n a b)

theorem sizeInitial (b : Bool) : (initial b).length=70 := by cases b <;> rfl
theorem sizeRecord (a b : Bool) : (record a b).length=18 := by cases b <;> rfl
theorem generatedPair (n : Nat) (a b : Bool) :
    ∃v,payload n a b=a::b::v := by cases b <;> exact ⟨_,rfl⟩

variable (n : Nat) (a b : Bool)

theorem lengthStem : (stem n b).length=stage n := by
  rw [stem,List.length_append,List.length_append,sizeInitial,Flag.sizeRep];rfl

theorem lengthPayload : (payload n a b).length=pass n := by
  rw [payload,List.length_append,sizeRecord,data,Flag.sizeRep];rfl

theorem lengthInput : (input n a b).length=stage n+(if a then pass n else 0) := by
  rw [input,List.length_append,lengthStem,extension,Flag.extension]
  cases a <;> simp [Flag.jump,Flag.sizeRep,blank,pass] <;> omega

theorem extra : pass n=Flag.pass (n+2) := by unfold pass Flag.pass;omega

end Rule30.Copper.Fuse
