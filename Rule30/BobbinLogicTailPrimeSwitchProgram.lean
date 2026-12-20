import Rule30.BobbinLogicTailPrimeSwitchFront
import Rule30.BobbinLogicTailPrimeSwitchRear
import Rule30.BobbinLogicTailPrimeX
import Rule30.BobbinLogicTailPrimeZ

/-!
Two uses of the switch with opposite signs give an exactly balanced
pair of permutations. Both use the same raw width and delay in all modes.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime.Switch
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rule30.Complexity.Actions (xp xg)

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 2048

theorem turn (b : Bool) (i : Fin 5) :
    Trio.Panel (pattern i) (pattern (sendTo b i)) (tape (switch b)) 1564 (cost b i) := by
  have e := (entry i).follow (leave b i)
  have p : ∀b i,costHead i+costTail b i=cost b i := by decide +kernel
  have f : (fun s => tape front (tape (slots b) s))=tape (switch b) := by
    funext s
    exact (tape_append _ _ _).symm
  rw [p,f,←span_append,←show switch b=front++slots b from rfl,span_switch] at e
  exact e

inductive Part where
  | x | z | set (b : Bool)
  deriving Repr

open Part

def word : Part → List Tile
  | .x => X
  | .z => Z
  | .set b => switch b

def duration : Part → Fin 5 → Nat
  | .x => xg
  | .z => zg
  | .set b => cost b

def dest : Part → Fin 5 → Fin 5
  | .x => xp
  | .z => zp
  | .set b => sendTo b

theorem part (p : Part) (i : Fin 5) :
    Trio.Panel (pattern i) (pattern (dest p i)) (tape (word p))
      (span (word p)) (duration p i) := by
  cases p
  · exact xgate i
  · exact zgate i
  · rw [word,span_switch]
    exact turn _ i

def delay : List Part → Fin 5 → Nat
  | [], _ => 0
  | p::ps,i => duration p i + delay ps (dest p i)

def apply : List Part → Fin 5 → Fin 5
  | [], i => i
  | p::ps, i => apply ps (dest p i)

theorem compose (v : List Part) (i : Fin 5) :
    Trio.Panel (pattern i) (pattern (apply v i)) (tape (v.flatMap word))
      (span (v.flatMap word)) (delay v i) := by
  induction v generalizing i with
  | nil => exact Trio.Logic.idle _
  | cons p ps ih =>
    have e := (part p i).follow (ih (dest p i))
    have f : tape (word p ++ ps.flatMap word) =
        fun s => tape (word p) (tape (ps.flatMap word) s) := by
      funext s
      exact tape_append _ _ _
    rw [List.flatMap_cons,f,span_append]
    exact e

def program (b : Bool) : List Part :=
  [.set true,x,.set true,.set (!b),x,z,x,.set false,.set false,.set b,x]

def block (b : Bool) := (program b).flatMap word

def update : Bool → Fin 5 → Fin 5
  | false, 0 => 2
  | false, 1 => 1
  | false, 2 => 3
  | false, 3 => 4
  | false, _ => 0
  | true, 0 => 2
  | true, 1 => 0
  | true, 2 => 3
  | true, 3 => 1
  | true, _ => 4

theorem balance : ∀b i,delay (program b) i=786 ∧ apply (program b) i=update b i := by
  decide +kernel

theorem span_block (b : Bool) : span (block b)=13472 := by
  have h : ∀p,span (word p)=(match p with | .x => 690 | .z => 1328 | .set _ => 1564) := by
    rintro (_|_|b)
    · rfl
    · rfl
    · exact span_switch b
  simp only [block,program,List.flatMap_cons,List.flatMap_nil,span_append,h,span] <;> rfl

theorem one (b : Bool) (i : Fin 5) :
    Trio.Panel (pattern i) (pattern (update b i)) (tape (block b)) 13472 786 := by
  have e := compose (program b) i
  rw [(balance b i).1,(balance b i).2,←block,span_block] at e
  exact e

def result : List Bool → Fin 5 → Fin 5
  | [], i => i
  | b::w, i => result w (update b i)

def layout (v : List Bool) := v.flatMap block

theorem span_layout (v : List Bool) : span (layout v)=13472*v.length := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [layout,List.flatMap_cons,span_append,span_block,←layout,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem many (v : List Bool) (i : Fin 5) :
    Trio.Panel (pattern i) (pattern (result v i)) (tape (layout v))
      (13472*v.length) (786*v.length) := by
  induction v generalizing i with
  | nil => exact Trio.Logic.idle _
  | cons b v ih =>
    have e := (one b i).follow (ih (update b i))
    have f : tape (layout (b::v))=fun s => tape (block b) (tape (layout v) s) := by
      funext s
      exact tape_append _ _ _
    rw [f,List.length_cons,Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ 13472,Nat.add_comm _ 786]
    exact e

theorem result_append (u v : List Bool) (i : Fin 5) :
    result (u++v) i=result v (result u i) := by
  induction u generalizing i with
  | nil => rfl
  | cons b u ih => exact ih (update b i)

def translate : Five.Op → List Bool
  | .s => parse "101100010"
  | .c => parse "001"
  | .m => []

theorem instruction (a : Five.Op) (h : a≠.m) (j : Fin 5) :
    result (translate a) j=a.update j := by
  cases a
  · decide +revert +kernel
  · decide +revert +kernel
  · contradiction

theorem translated (w : List Five.Op) (h : Five.Op.m ∉ w) (j : Fin 5) :
    result (w.flatMap translate) j=Five.apply w j := by
  induction w generalizing j with
  | nil => rfl
  | cons a w ih =>
    simp only [List.mem_cons,not_or] at h
    rw [List.flatMap_cons,result_append,instruction a (Ne.symm h.1),ih h.2,Five.apply]

theorem symmetric (f : Five.Map) (h : Five.OneToOne f) :
    result ((Five.complete f).flatMap translate)=f := by
  funext j
  rw [translated _ (Five.permutation h),Five.correct]

end Field.Pair.Prime.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
