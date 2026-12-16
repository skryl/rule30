import Rule30.QueueVetoFuseTrackVeto

/-! A finite patch with fixed western and eastern periods. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Flare.Mill (slide slideRun)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false

def stop (a : Trial) := Span.stop a.P-a.shift

def code (f : Word → Trial) : Encoding where
  left := ⟨List.ofFn fun i : Fin 143 => Queue.Flare.bit (46-↑i.val),
    by rw [List.length_ofFn];decide⟩
  right := Watched.code.right
  start _ := -58
  data w := Span.patch (-58) (stop (f w)) (f w).seed

theorem top (a : Trial) (i : Int) (l : stop a<i) : a.seed i=false := by
  have g : Span.stop a.P<i+a.shift := by unfold stop at l;omega
  have z := a.address
  have v : 1≤Span.stop a.P := by unfold Span.stop;omega
  rw [a.first _ (by unfold Trial.d at z;omega)]
  exact Span.outside a.P (Weave.input a.w) _ (Or.inr g)

theorem encoded (f : Word → Trial) (w : Word) :
    (code f).row w=(f w).seed := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i e
    rw [(f w).exterior _ e]
    simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [Span.patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show (-58:Int)+↑(i-(-58)).toNat=i by omega]
  rename_i e
  simp only [Span.patch,List.length_ofFn] at e
  rw [top _ _ (by omega)]
  simp [Watched.code,Period.read]

end Rule30.QueueVeto.FuseTrack
