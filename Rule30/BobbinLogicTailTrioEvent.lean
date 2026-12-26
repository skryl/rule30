import Rule30.BobbinLogicTailTrioFeedback
import Rule30.BobbinLogicTailTrioCountdown
import Rule30.BobbinLogicTailTrioEnd

/-! A fixed 17-symbol interior survives the entire arithmetic prefix.
The last operation either expands the interior or leaves it idle.
A single word after it interprets the measured phase difference. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

def removeCode (i : Site) : Factor.Op :=
  if i=2 then table i else ⟨⟨0,0,0⟩,0⟩

def remove : Instruction :=
  ⟨removeCode,by decide +kernel,by decide +kernel⟩

def driver (f : Bool → Tape) : Pair :=
  Control.stack (one remove) ⟨enter,leave ++ later 1 (reader f)⟩

theorem write (f : Bool → Tape) (b : Bool) :
    turns (board ((driver f).load (mark true)) (digit (index b))) 100 =
      board (mark b ++ reader f) 0 := by
  have h : Steps (fun _ => remove) 0 (digit (index b)) [b] 0 := by
    cases b
    · exact .step (b:=false) (x:=0) .done
    · exact .step (b:=true) (x:=0) .done
  have d := deliver 1 (reader f) [b] rfl
  rw [show trace [b]=mode b from List.append_nil _] at d
  have a : Sends (trace [b]) (wrapped true cold ++ later 1 (reader f))
      (trace [b]) (mark b ++ reader f) := by
    rw [show trace [b]=mode b from List.append_nil _]
    exact (trigger b).join d
  have e : (driver f).load (mark true) =
      (one remove).load (wrapped true cold ++ later 1 (reader f)) := by
    rw [driver,Control.stackLoad]
    simp only [Pair.load,wrapped,List.append_assoc]
    rfl
  rw [e]
  exact single (fun _ => remove) 0 h rfl a

def controller (p : Program) (t n : Nat) (f : Bool → Tape) :=
  (merge n (program p t n) (driver f)).load (mark true)

def boot (p : Program) (t n : Nat) (f : Bool → Tape) (x : Nat) :=
  Trio.tape (controller p t n f) x

variable {p : Program} {t n x : Nat} {w : Word} {b : Bool}

theorem run (f : Bool → Tape)
    (h : Steps p t x w (digit (index b))) (l : w.length=n) :
    turns (board (controller p t n f) x) (100*n+119) = board (f b) 0 := by
  have d := ((deliver n (driver f).west w l).join (wait w)).join
    (deliver n (driver f).east w l)
  have r : turns (board (controller p t n f) x) (100*n) =
      board ((driver f).load (mark true)) (digit (index b)) := by
    rw [controller,layout]
    exact works p t n h l d
  rw [turns.add,r,show 119=100+19 from rfl,turns.add,write,readMark]

theorem source (f : Bool → Tape)
    (h : Steps p t x w (digit (index b))) (l : w.length=n) :
    let a := boot p t n f x
    read a (stamp a (100*n+119))=board (f b) 0 := by
  dsimp only
  rw [Fifo.exact,boot]
  have e (v : Tape) (z : Nat) : scan 0 (Trio.tape v z)=board v z := Energy.install _ _
  rw [e]
  exact run f h l

theorem halt (h : Steps p t x w (digit (index b))) (l : w.length=n) :
    (∃j,line Bobbin.source (boot p t n Branch.answer x) j=[]) ↔ b=true :=
  Branch.iff_answer ⟨_,run Branch.answer h l⟩

theorem eight : Steps demo 0 8 [false,false] (digit (index true)) :=
  .step (b:=false) (x:=1) (.step (b:=false) (x:=0) .done)

theorem three : Steps demo 0 3 [false,true] (digit (index false)) :=
  .step (b:=false) (x:=0) (.step (b:=true) (x:=0) .done)

theorem routes (f : Bool → Tape) :
    read (boot demo 0 2 f 8) (stamp (boot demo 0 2 f 8) 319)=board (f true) 0 ∧
    read (boot demo 0 2 f 3) (stamp (boot demo 0 2 f 3) 319)=board (f false) 0 :=
  ⟨source (n:=2) f eight rfl,source (n:=2) f three rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback
