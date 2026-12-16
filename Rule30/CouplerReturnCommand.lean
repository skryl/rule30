import Rule30.CouplerReturnClock
import Rule30.CompassQueueFlareFocusPath

/-! A concrete source command exposing one selected bit. It is
offset nine in the generated true-phase sweep and writes the
encoded program text precisely on high. -/
namespace Rule30.Coupler.Return
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxHeartbeats 470000
set_option exponentiation.threshold 640
set_option maxRecDepth 10000
set_option Elab.async false

variable {P w : Word} {q h : Nat} {b : Bool}
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (state live)
open Weave (clock)

def out (P : Word) (b : Bool) := Weave.middle ((table P).write true b)
def atStep (P w : Word) (i : Nat) := (state (prog P) (Weave.input w) i).tape
def index (q h : Nat) := date q h+9
def ReadsAt (P w : Word) (q k : Nat) (b : Bool) :=
  live (prog P) (Weave.input w) (k+1) ∧ ∃ v,
    atStep P w k=b::v ∧ (b::v).length≤32*q+47 ∧
    atStep P w (k+1)=v++(if b then out P true else [])

theorem outputLength (P : Word) (c : Bool) :
    (out P c).length=8*(Track.emit P c).length+4 := by
  have e : (table P).write true c=(Track.emit P c).map some++[none] := by
    simp [table,machine,Weave.Machine.compile,Weave.Machine.route]
  rw [out,e,Weave.cost_middle,List.length_append,List.length_map,
    List.filterMap_append,List.length_append]
  have v (x : Word) : (List.filterMap id (x.map some)).length=x.length := by
    induction x with
    | nil => rfl
    | cons d x ih => rw [List.map_cons,List.filterMap_cons];simp [ih]
  rw [v,show (([none] : Weave.Script).filterMap id).length=0 from rfl,
    show ([none] : Weave.Script).length=1 from rfl]
  omega

theorem limit (g : Shape P q) (c : Bool) : (out P c).length≤8*q+20 := by
  rw [outputLength]
  cases c <;> simp [Track.emit,g.1] <;> omega

theorem unpack {v : Word} (p : plate v q b) : ∃ c u,v=c::b::u ∧ u.length=2*q := by
  have k := p.2 0 (by omega)
  have l := p.1
  cases v with
  | nil => simp at l
  | cons c v =>
    cases v with
    | nil => simp at l
    | cons d v =>
      have e : d=b := Option.some.inj k
      rw [List.length_cons,List.length_cons] at l
      exact ⟨c,v,by rw [e],by omega⟩

theorem access (P : Word) (c b : Bool) (v : Word) :
    let m := Weave.start (table P) (true,c::b::v)
    let t := List.replicate 6 false++Weave.input v++out P c++(if b then [] else out P false)
    (iterateSource CTS.next m 9).tape=b::t ∧
    (iterateSource CTS.next m 10).tape=t++(if b then out P true else []) := by
  have e : iterateSource CTS.next (Weave.start (table P) (true,c::b::v)) 8=
      ⟨Weave.slot true,Weave.input (b::v)++out P c⟩ := by
    have a := Code.passBy (p:=prog P) (Weave.slot true) (Weave.letter c) (Weave.input (b::v))
    unfold prog at a
    rw [Weave.at_letter,show (Weave.letter c).length=8*1 by cases c <;> rfl,
      Weave.fixed] at a
    exact a
  dsimp only
  rw [show 9=8+1 from rfl,show 10=8+2 from rfl,Code.plus,Code.plus _ 8 2,e]
  cases b <;> simp only [Bool.false_eq_true,if_true,if_false,List.append_nil] <;> exact ⟨rfl,rfl⟩

end Rule30.Coupler.Return
