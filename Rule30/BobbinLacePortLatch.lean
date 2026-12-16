import Rule30.BobbinLacePortProgram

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

/-! Register r retains each observed discrepancy through later
operations. These equations will be lifted to the physical rail. -/
variable (u : Pairs) (i : Reg)

theorem lead (w : Word) : second (compute (w.map loadQ) i)=second i := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons,compute,ih,loadQ,(parts _ _).2]

theorem initial : second (compute (beginAt u) i)=second i := by
  rw [beginAt,lead]

theorem finalPart : second (compute (finishAt u) i)=second i := by
  rw [finishAt,add]
  suffices h : ∀ (w : Word) (j : Reg), second (compute (w.flatMap (fun x => if x then [loadQ false] else [])) j)=second j by
    rw [h,List.replicate_succ,List.replicate_succ,List.replicate_succ,List.replicate_zero]
    simp only [compute,loadQ,(parts _ _).2]
  intro w i
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact ih _
    rw [List.flatMap_cons,if_pos rfl,List.cons_append,List.nil_append,compute,
      ih,loadQ,(parts _ _).2]

theorem scanned : second (compute (sweep u) i)=(second i || bad u) := by
  induction u generalizing i with
  | nil => simp [sweep,bad,compute]
  | cons x u ih =>
    obtain ⟨a,b⟩ := x
    rw [sweep,List.flatMap_cons,←sweep,add,ih,sequence,add,lead,pulse,(parts _ _).2,
      mismatch,Bool.or_assoc]

theorem verdict :
    accept (compute (script u) 0)=true ↔ same u := by
  rw [accept,script,add,finalPart,add,scanned,initial,show second 0=false from rfl]
  simp [same,bad]

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
