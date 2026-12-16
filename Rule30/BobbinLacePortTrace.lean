import Rule30.BobbinLacePortAlarm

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

/-! At each register boundary the low component gives exactly
one emitted bit. All three full turns agree symbol by symbol. -/
variable (u : Pairs) (i : Reg)

theorem direct (w : Word) : emit (w.map loadQ) i=w := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons,emit,ih,loadQ,(parts _ _).1]

theorem joined (x : Letter) : emit (sequence x) i=printed (block x) := by
  obtain ⟨a,b⟩ := x
  rw [sequence,merge,direct]
  simp only [actions,emit,loadQ,compareQ,(parts _ _).1]
  cases a <;> cases b <;> rfl

theorem comparison : emit (sweep u) i=leftOf u := by
  induction u generalizing i with
  | nil => rfl
  | cons x u ih =>
    rw [sweep,List.flatMap_cons,←sweep,merge,joined,ih,leftOf,
      leftOf,List.flatMap_cons]
    exact (List.flatMap_append).symm

def zeros (u : Pairs) := List.replicate (tally u) false

theorem ending : emit (finishAt u) i=[false,false,false] ++ zeros u := by
  have h (w : Word) (j : Reg) :
      emit (w.flatMap (fun x => if x then [loadQ false] else [])) j=
        List.replicate (w.count true) false := by
    induction w generalizing j with
    | nil => rfl
    | cons b w ih =>
      cases b
      · simp [List.count_cons,ih]
      rw [List.flatMap_cons,if_pos rfl,List.cons_append,List.nil_append,
          emit,ih,loadQ,(parts _ _).1,List.count_cons_self,List.replicate_succ]
  rw [finishAt,merge,h,List.replicate_succ,List.replicate_succ,List.replicate_succ,
    List.replicate_zero]
  simp [emit,loadQ,parts,zeros,tally]

theorem allBits :
    emit (script u) i=stream u ++ printed (code u) ++ zeros u := by
  rw [script,merge,merge,beginAt,direct,comparison,ending,List.append_assoc]
  have h : printed (code u)=leftOf u++[false,false,false] := by
    rw [code,printed,List.flatMap_append];rfl
  rw [h,List.append_assoc,List.append_assoc]

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
