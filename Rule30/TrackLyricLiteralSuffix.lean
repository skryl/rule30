import Rule30.TrackLyricLiteralAlarm

/-! During the input pass, the retained physical bit tests the actual
generated suffix of the literal binary tag queue. The suffix begins
after the remaining original letters. Its high cells at 26 mod 48 are
observed through site 2 at every block boundary. The last boundary
hands this same predicate to the permanent stationary alarm. -/
namespace Rule30.TrackLyric.Literal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Penta.Toll.East.StrikeGrid.Fifo
open Interval (state)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 850

def generatedTail (u v : Word) :=
  (state (u++v) (8*u.length)).tape.drop (8*v.length)

def marked (s : Word) : Prop := ∃i : Nat,s[48*i+26]?=some true

def records (u : Word) := Weave.middle (u.flatMap (Interval.step.compile.write false))

theorem queue (u v : Word) :
    (state (u++v) (8*u.length)).tape=Weave.input v++records u := by
  have h := Code.passBy (p:=Weave.program Interval.step.compile) (Weave.slot false)
    (Weave.input u) (Weave.input v)
  rw [Weave.length,Weave.written] at h
  have d : Weave.input (u++v)=Weave.input u++Weave.input v := List.flatMap_append
  change (iterateSource CTS.next
    (⟨Weave.slot false,Weave.input (u++v)⟩ : CTS.Config (Weave.program Interval.step.compile))
    (8*u.length)).tape=_
  rw [d,h]
  rfl

theorem generatedTail_eq (u v : Word) : generatedTail u v=records u := by
  rw [generatedTail,queue,←Weave.length v,List.drop_left]

theorem record (a : Bool) (u : Word) :
    records (a::u)=(Weave.middle (Interval.step.compile.write false a))++records u := by
  unfold records Weave.middle
  rw [List.flatMap_cons,List.flatMap_append]

theorem cell (u : Word) (i : Nat) : (records u)[12*i+2]?=u[i]?.map Bool.not := by
  induction u generalizing i with
  | nil => simp [records,Weave.middle]
  | cons b u ih =>
    rw [record]
    have l : (Weave.middle (Interval.step.compile.write false b)).length=12 := by cases b <;> rfl
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by omega)]
      cases b <;> rfl
    | succ i =>
      rw [List.getElem?_append_right (by omega),l,show 12*(i+1)+2-12=12*i+2 by omega,
        List.getElem?_cons_succ,ih]

theorem suffix (u v : Word) : marked (generatedTail u v) ↔ event u := by
  rw [generatedTail_eq,marked,event,List.count_pos_iff,List.mem_iff_getElem?,Interval.selected]
  apply exists_congr
  intro i
  rw [pick_at_of_pos (by decide),show 48*i+26=12*(4*i+2)+2 by omega,cell]
  cases u[4*i+2]? with
  | none => simp
  | some b => cases b <;> decide

theorem collected (u v : Word) :
    Masked.flag mask (Weave.input (u++v)) (8*u.length)=true ↔ event u := by
  have d : Weave.input (u++v)=Weave.input u++Weave.input v := List.flatMap_append
  rw [←positions,←Weave.length u,d,Masked.fires,Masked.fires]
  apply exists_congr
  intro i
  apply and_congr_right
  intro l
  rw [List.getElem?_append_left l]

theorem stored (u v east : Word) (l : v≠[]) :
    let x := run ((install (u++v)).row east) (524288*(8*u.length))
    x 2=false ↔ marked (generatedTail u v) := by
  have n : 8*u.length<8*(u++v).length := by
    rw [List.length_append]
    have : 0<v.length := List.length_pos_iff.mpr l
    omega
  have r := (original _ east n).2.2.2
  dsimp only
  rw [r,suffix,←collected u v]
  simp

theorem handed (w east : Word) (t : Nat) :
    Plate.alarm.fires (run ((install w).row east) t) ↔
      marked ((state w (8*w.length)).tape) ∧ dates w 69537 t := by
  have h := suffix w []
  simp only [generatedTail,List.append_nil,List.length_nil,Nat.mul_zero,List.drop_zero] at h
  rw [allWords,h]

end Rule30.TrackLyric.Literal
