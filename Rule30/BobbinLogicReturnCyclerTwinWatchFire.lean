import Rule30.BobbinLogicReturnCyclerTwinWatchRun

/-! A fixed six-command source-head detector for all inputs to
the two-cell example. It needs neither the command phase nor any
knowledge of sweep boundaries. A Rule 30 implementation remains
a separate question. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Wave.Watch
open HiddenTile.Ivy.Fifo (Word line)
open Action (act below)
open Turing
set_option Elab.async false
set_option maxRecDepth 16000

def notice : Word := [true,false,false,false,false,false,false,false,true]

theorem signal :
    ∃v,children (below prefixWord (high.take 5))=notice++(pattern++v) := by
  have e : below prefixWord (high.take 5)=[0,3,4,4,0,1,0,0,1,0,1,2,2,3,4,4,0,2,2,4,0,1] := by
    rw [←Front.result.eq]
    decide +kernel
  rw [e]
  exact ⟨false::children [0,1,0,0,1,0,1,2,2,3,4,4,0,2,2,4,0,1],rfl⟩

theorem fire (n y : Nat) :
    Sees (input n (5*y+1)) (stamp (input n (5*y+1)) 6+9) pattern := by
  let w := input n (5*y+1)
  let t := stamp w 6
  have k : 4::act (frame n (5*y+1)) high=high++[0] := by rw [fail];rfl
  have g := atSweep k (show 5≤high.length by decide)
  have i : frame n (5*y+1) = prefixWord++(bank n++count (5*y+1)++tail) :=
    by simp only [frame,List.append_assoc]
  obtain ⟨r,h⟩ := signal
  have a : ∃v,line source w t=notice++(pattern++v) := by
    unfold t w
    rw [show 6=5+1 from rfl,stamp,produced,Fifo.exact,input,Energy.install,g,i,Action.below.product,
      children,List.flatMap_append,←children,h,List.append_assoc,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨v,l⟩ := a
  have j := sweep l
  rw [List.append_assoc] at j
  exact atFront j

theorem decision (n y : Nat) (b : Bool) :
    (∃t,Sees (input n (5*y+cell b)) t pattern) ↔ b=true := by
  cases b with
  | false =>
    exact iff_of_false (fun ⟨t,e⟩ => silent n y t e) (by decide)
  | true => exact iff_of_true ⟨_,fire n y⟩ rfl

theorem detects (b : Bool) (west east : List Bool) :
    (∃t, Sees (input (number 5 (b::west)) (number 5 east)) t pattern) ↔
      ∃m, HaltsBy table ⟨0,b,west,east⟩ m := by
  rw [←Duo.eventually accepted,initial,reading 5 east,decision]
  let n := number 5 (b::west)
  let y := number 5 east.tail
  cases east.headD false with
  | false =>
    refine iff_of_false (by decide) ?_
    rintro ⟨j,v⟩
    have a : (line source (input n (5*y)) (stamp (input n (5*y)) (7*j+1)))[2]?=some true := v
    rw [quietAt] at a
    contradiction
  | true => exact iff_of_true rfl ⟨1,loudAt n y⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Wave.Watch
