import Rule30.BobbinLacePortMap

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
open HiddenTile.Ivy.Fifo (Word line)
open Watched (alarm)
open Watched.Control Watched.Control.Motion
open Duet (Map first second compute select)
open Duet.Sync (ticks pad machine)
open Twelve.Guard (deadline)
set_option maxRecDepth 5200
set_option maxHeartbeats 1300000
set_option Elab.async false

/-! The initial two turns are literal input records, then their
complements. A skip is installed for each Y in the final pass. -/

def stream (u : Pairs) := start u ++ children (letters (code u))
def beginAt (u : Pairs) := (stream u).map loadQ
def finishAt (u : Pairs) := List.replicate 3 (loadQ false) ++ (code u).flatMap
  (fun x => if x then [loadQ false] else [])
def script (u : Pairs) := beginAt u ++ sweep u ++ finishAt u
def accept (i : Reg) := !second i
def full (u : Pairs) := select (script u) accept

variable (u : Pairs)

theorem leadLength : (stream u).length=secondEnd u := by
  rw [stream,List.length_append,start,load.length,lettersLength,secondEnd]
  omega

theorem beginLength : (beginAt u).length=secondEnd u := by
  rw [beginAt,List.length_map,leadLength]

theorem sweepLength : (sweep u).length=(leftOf u).length := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [sweep,List.flatMap_cons,List.length_append,length,←sweep,ih,
      leftOf,leftOf,List.flatMap_cons,printed,printed,List.flatMap_append,List.length_append]
    rfl

theorem extra : (finishAt u).length=3+tally u := by
  have e (w : Word) : (w.flatMap (fun x => if x then [loadQ false] else [])).length=
      w.count true := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      cases b <;> simp [List.count_cons] <;> omega
  rw [finishAt,List.length_append,e]
  rfl

theorem total : (full u).length=last u+1 := by
  have d : (printed (code u)).length=(leftOf u).length+3 := by
    rw [code,printed,List.flatMap_append,List.length_append]
    rfl
  rw [measure] at d
  rw [full,select,List.length_append,List.length_cons,List.length_nil,
      script,List.length_append,List.length_append,beginLength,sweepLength,extra]
  unfold last secondEnd tally
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
