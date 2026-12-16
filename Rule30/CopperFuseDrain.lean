import Rule30.CopperFuseWrite

/-! Three post-read tapes drain. The fourth returns to the productive
seven-command cycle of Flag. -/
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
def rest (a b : Bool) := (script 1 (record a b)).2
def extraSteps (a b : Bool) := if b then 2 else if a then 184 else 65

theorem terminal (a b : Bool) (w : Word) :
    iterateSource CTS.next (cfg 1 (record a b++w)) 18=cfg 5 (w++rest a b) := by
  have h : (script 1 (record a b)).1=5 := by cases a <;> cases b <;> decide +kernel
  rw [←sizeRecord a b,process,h,rest]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
theorem drain (a b : Bool) (h : active a b) :
    iterateSource CTS.next (cfg 5 (rest a b)) (extraSteps a b)=cfg 0 [] := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  contradiction

variable (n : Nat) (a b : Bool)

theorem last : current n a b (stop n)=cfg 5 (rest a b) := by
  rw [stop,current,state,plus]
  change iterateSource CTS.next (current n a b (count n)) _=_
  rw [generated,pass,plus,payload,terminal,data,
    Flag.consume 5 cell [] (by simpa using Flag.removed),Flag.erasedRep,List.append_nil]

theorem empty (h : active a b) :
    current n a b (stop n+extraSteps a b)=cfg 0 [] := by
  rw [current,state,plus]
  change iterateSource CTS.next (current n a b (stop n)) _=_
  rw [last,drain a b h]

theorem right (a : Bool) : payload n a true=Flag.produced (n+2) a := by
  rw [payload,record,rightWord,Flag.produced,data,data]
  simp [Flag.rep,List.append_assoc]

theorem linked (i : Nat) : current n a true (stage n+i)=
    Flag.current (n+2) a (Flag.stage (n+2)+i) := by
  rw [current,Flag.current,state,state,plus,plus]
  change iterateSource CTS.next (current n a true (stage n)) _=
    iterateSource CTS.next (Flag.current (n+2) a (Flag.stage (n+2))) _
  rw [written,Flag.written,right]
  rfl

theorem loop (j : Nat) : current n true true (stop n+7*j)=cfg 5 Flag.carrier := by
  rw [stop,count,Nat.add_assoc (stage n+pass n),Nat.add_assoc,linked,extra,
    ←Nat.add_assoc,←Nat.add_assoc]
  exact Flag.recycle (n+2) j

end Rule30.Copper.Fuse
