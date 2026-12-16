import Rule30.BobbinBoardCells

/-! The earlier three writes in the prelude move the new X to the
desired phase. Each discrepancy advances this marker by twenty
commands. All shifted tests fall inside the common zero margin. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Return
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)
open Mark (middle thirds errors)
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option Elab.async false

def sweepAt (n : Nat) := 1190*n+349
def cursor (u : Pairs) := sweepAt u.length+(children (u.flatMap Mark.middle)).length
def index (n : Nat) := 1300*n+367
def width (n : Nat) := 40*n+15
def endAt (n : Nat) := 1340*n+389
def back (u : Pairs) := children end2++(children (u.flatMap thirds)++[false,false,false])
def margin (u : Pairs) := List.replicate (20*u.length+4) false++back u

variable (u : Pairs)

theorem launch : stamp (input u) 3=sweepAt u.length := by
  rw [stamp,input,time,printedAt,measure,(encoded u).1,(encoded u).2,sweepAt]
  omega

theorem date : cursor u+18+20*errors u=index u.length := by
  have := (Mark.block2 u).2
  unfold cursor sweepAt index
  omega

theorem whole : line source (input u) (sweepAt u.length)=
    children (u.flatMap Mark.middle)++children (tail2 u.length) := by
  rw [←launch,stamp,produced,Fifo.exact,two]
  exact joined _ _

theorem front : line source (input u) (cursor u)=
    before++(true::(List.replicate (20*u.length+4) false++
      (children end2++children (u.flatMap thirds)))) := by
  have h : phase (sweepAt u.length)=4 := by
    apply Fin.ext
    change sweepAt u.length%5=4
    unfold sweepAt
    omega
  have g := sweep (whole u)
  rw [h] at g
  change line source (input u) (cursor u)=
    children (tail2 u.length)++children (send 4 (u.flatMap Mark.middle)).ones at g
  rw [(Mark.block2 u).1,layout] at g
  simpa only [List.append_assoc,List.cons_append] using g

theorem marker : line source (input u) (cursor u+18)=true::margin u := by
  have h := sweep (front u)
  have p : phase (cursor u)=4 := by
    apply Fin.ext
    change cursor u%5=4
    have g := date u
    unfold index at g
    omega
  rw [payment.1,p,payment.2] at h
  simpa only [List.cons_append,List.append_assoc,margin,back] using h

theorem paid : line source (input u) (cursor u+19)=margin u++X := by
  have h : table source (cursor u+18)=X := by
    change birth (phase (cursor u+18))=_
    have p : phase (cursor u+18)=2 := by
      apply Fin.ext
      change (cursor u+18)%5=2
      have g := date u
      unfold index at g
      omega
    rw [p]
    rfl
  rw [show cursor u+19=cursor u+18+1 from rfl,tick,marker,h]
  rfl

theorem arrived (h : same u) : line source (input u) (index u.length)=true::margin u := by
  have d := date u
  rw [(Mark.bound u).2.mpr h] at d
  rw [show index u.length=cursor u+18 by omega]
  exact marker u

theorem earlier (h : ¬same u) : line source (input u) (index u.length)=
    false::(List.replicate (20*(u.length-errors u)+4) false++(back u++X)) := by
  have d := date u
  have b := (Mark.bound u).1
  have bad := mt (Mark.bound u).2.mp h
  have e := paid u
  rw [margin,List.append_assoc] at e
  have a := Mark.zeros (20*errors u-1) (by omega) e
  rw [show cursor u+19+(20*errors u-1)=index u.length by omega,
      show 20*u.length+4-(20*errors u-1)=20*(u.length-errors u)+4+1 by omega,
      List.replicate_succ,List.cons_append] at a
  exact a

theorem chamber : (back u).length=20*u.length+15*errors u+10 := by
  rw [back,List.length_append,List.length_append,(Mark.block3 u).2,
    show (children end2).length=7 from rfl]
  simp
  omega

theorem sizeAt (h : same u) :
    (line source (input u) (index u.length)).length=width u.length := by
  rw [arrived u h,List.length_cons,margin,List.length_append,List.length_replicate,
    chamber,(Mark.bound u).2.mpr h,width]
  omega

theorem head : ∃ v,line source (input u) (index u.length)=QueueVeto.Compare.same u::v := by
  cases e : QueueVeto.Compare.same u
  · rw [earlier u (mt (Mark.agrees u).mpr (by rw [e];decide))]
    exact ⟨_,rfl⟩
  rw [arrived u ((Mark.agrees u).mp e)]
  exact ⟨_,rfl⟩

theorem fits : (line source (input u) (index u.length)).length≤width u.length := by
  by_cases h : same u
  · exact Nat.le_of_eq (sizeAt u h)
  have b := (Mark.bound u).1
  have m := mt (Mark.bound u).2.mp h
  rw [earlier u h,List.length_cons,List.length_append,List.length_replicate,
    List.length_append,chamber,show X.length=5 from rfl,width]
  omega

theorem writing :
    let i := index u.length
    ∃ v,line source (input u) i=QueueVeto.Compare.same u::v ∧
      line source (input u) (i+1)=if QueueVeto.Compare.same u then v++X else v := by
  obtain ⟨v,e⟩ := head u
  have p : phase (index u.length)=2 := by
    apply Fin.ext
    change index u.length%5=2
    unfold index
    omega
  have a : table source (index u.length)=X := by
    change birth (phase (index u.length))=_
    rw [p]
    rfl
  exact ⟨v,e,by rw [tick,e,a];rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Return
