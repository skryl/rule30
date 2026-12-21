import Rule30.BobbinLogicReturnCyclerTwinWatchFire
import Rule30.BobbinLogicReturnCyclerTwinFinite

/-! A positive instance of the finite controller search. The same
frame takes the entire left stack and the head followed by the right
stack, without first deciding which instruction to use. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Wave
open Turing
set_option Elab.async false
set_option maxRecDepth 24000

def loader : Loader := ⟨7,⟨control,unit,[],pulse,tail⟩⟩

theorem loaderWord (x y : Nat) : word (tag loader.start) x y=frame x y := by
  simp only [loader,word,tag,frame,prefixWord,bank,count,List.append_nil,List.append_assoc]

theorem works : prepared table program 1 loader := by
  intro b
  cases b
  · change passage 7 true (adjust loader.start 1 0 5 0) back
    refine given (s:=low) (q:=4) (live:=true) rfl ?_ (fun _ => rfl) ?_
    · exact congrArg List.head? enters.2
    intro x y
    rw [placed,loaderWord,backWord,Nat.one_mul,Nat.add_zero,Nat.add_zero]
    exact ⟨(pass x y).1,fun _ => congrArg (send 0) (pass x y).2⟩
  · change passage 7 false (adjust loader.start 1 0 5 1) back
    refine given (s:=high) (q:=0) (live:=false) rfl ?_ (fun e => nomatch e) ?_
    · exact congrArg List.head? terminal.2
    intro x y
    rw [placed,loaderWord,Nat.one_mul,Nat.add_zero]
    exact ⟨fail _ _,fun e => nomatch e⟩

theorem positive : search table 1 loader 5 7 1=true :=
  (finite (p:=table) (s:=1) (depth:=1) (by decide) loader 5 7).mpr
    ⟨program.layout,accepted,works⟩

theorem starts (b : Bool) (west east : List Bool) :
    load program loader b west east=input (number 5 west) (number 5 (b::east)) := by
  change Energy.literal 4 (word (tag loader.start) (number 5 west) (number 5 (b::east)))=_
  rw [loaderWord]
  rfl

theorem allLoaded (b : Bool) (west east : List Bool) (n : Nat) :
    flagged program (input (number 5 west) (number 5 (b::east))) 7 n ↔
      HaltsBy table ⟨1,b,west,east⟩ n := by
  rw [←starts]
  exact shared accepted works _ _ _ _

namespace Watch

theorem loaded (b : Bool) (west east : List Bool) :
    (∃t, Sees (load program loader b west east) t pattern) ↔
      ∃m, HaltsBy table ⟨1,b,west,east⟩ m := by
  have v : number 5 (b::east)=5*number 5 east+cell b := rfl
  rw [starts,v,decision]
  simp only [←allLoaded,v]
  cases b
  · refine iff_of_false (by decide) ?_
    rintro ⟨m,j,_,e⟩
    change (HiddenTile.Ivy.Fifo.line source (input (number 5 west) (5*number 5 east))
      (stamp (input (number 5 west) (5*number 5 east)) (7+7*j+1)))[2]?=some true at e
    rw [show 7+7*j=7*(j+1) by omega,quietAt] at e
    contradiction
  · exact iff_of_true rfl ⟨0,0,by decide,loudAt _ _⟩

end Watch
end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Wave
