import Rule30.GridRevisitMajorityHigherShiftStore
import Rule30.HiddenTileFirCore

/-!
A protected answer arrives unmasked at absolute site zero.
At the appointment every lower bit has a predetermined location.
The next two ticks use the arriving answer at stationary site one.
The allowed waiting time has no upper bound.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store
open Transit.Wake
open Carrier (ray background)
open Arithmetic (Tape)
open HiddenTile.Fir (view view_run)
set_option maxHeartbeats 1100000
set_option Elab.async false

def slide (n i m : Nat) := 28*(n+clock i+m+1)
def date (n i m : Nat) := slide n i m+(site i).toNat
def lag (n i m : Nat) := date n i m-n
def row (x : Row) (n i m : Nat) := view x (-↑(slide n i m))
def Serving (x : Row) (n i m : Nat) (v : Tape) (b : Bool) :=
  Stored x n i v (lag n i m) b

structure Station (y : Row) (b : Bool) : Prop where
  guard : y (-1)=false
  received : y 0=b
  high : y 1=true
  twin : y (-3)=y (-2)

variable {x y : Row} {n i m k : Nat} {v : Tape} {b : Bool}

theorem delay (n i m : Nat) : n+lag n i m=date n i m ∧ clock i+m<lag n i m := by
  unfold lag date slide
  omega

theorem locate (x : Row) (n i m t : Nat) (j : Int) :
    run (row x n i m) (date n i m+t) (j-site i-↑t)=ray (ray x (date n i m)) t j := by
  have p := positive i
  rw [row,view_run,view,←Carrier.add,ray,
    show -↑(slide n i m)+(j-site i-↑t)=j-↑(date n i m+t:Nat) by unfold date;omega]

theorem observe (x : Row) (n i m : Nat) (j : Int) :
    run (row x n i m) (date n i m) j=ray x (date n i m) (site i+j) := by
  have p := positive i
  rw [row,view_run,view,ray,show -↑(slide n i m)+j=site i+j-↑(date n i m) by unfold date;omega]

theorem Serving.receive (h : Serving x n i m v b) :
    Written (ray x (date n i m)) (date n i m+1) i v b := by
  have g := Stored.deliver h
  rw [(delay n i m).1] at g
  exact g

theorem Serving.west (h : Serving x n i m v b) {j : Int}
    (l : j≤↑(slide n i m)-28*↑n) : row x n i m j=background j := by
  have g := Stored.background h (↑(slide n i m)-j).toNat (by omega)
  rw [Commands.edge,Transit.Wake.start] at g
  rw [row,view,show -↑(slide n i m)+j= -↑(↑(slide n i m)-j).toNat by omega,g]
  unfold Carrier.background
  rw [show (-↑(↑(slide n i m)-j).toNat:Int)%28=j%28 by unfold slide at *;omega]

theorem Serving.lower (h : Serving x n i m v b) (l : k<i) :
    run (row x n i m) (date n i m) (site k-site i)=v k := by
  rw [observe,show site i+(site k-site i)=site k by omega]
  exact (h.receive.word k l).1

theorem Serving.live (h : Serving x n i m v b) :
    Armed (ray x (date n i m)) (clock i) (site i) := by
  have d := delay n i m
  have g := (protectedAt n i v (lag n i m)).load (show Stored x n i v _ b from h).earlier
  rw [←d.1,Carrier.add]
  exact g.arm _ (by omega)

theorem Serving.station (h : Serving x n i m v b) :
    Station (run (row x n i m) (date n i m)) b := by
  have a := h.live
  have g := a.guard 0
  have p := a.twin 0
  rw [Transit.Wake.start] at g p
  constructor <;> simp only [observe,←Int.sub_eq_add_neg,Int.add_zero]
  · exact g
  · exact h.receive.value
  · exact a.high
  exact p

theorem Station.execute (h : Station y b) :
    step y (-1)=(b ^^ y (-2)) ∧ step y 1=(!b) ∧
      run y 2 1=(b && !step y 2) := by
  have a : step y 0=true := by rw [step];simp [localRule,h.guard,h.high]
  have e : step y 1=(!b) := by rw [step];simp [localRule,h.received,h.high]
  refine ⟨?_,e,?_⟩
  · rw [step,show (-1:Int)-1= -2 by decide,show (-1:Int)+1=0 by decide]
    simp [localRule,h.guard,h.received,Bool.xor_comm]
  change step (step y) 1=_
  rw [step,show (1:Int)-1=0 by decide,show (1:Int)+1=2 by decide,a,e]
  cases b <;> cases step y 2 <;> rfl

theorem Station.write (h : Station y b) (c : Bool) :
    let z := HiddenTile.Relay.put y 0 c
    step z (-1)=(c ^^ y (-2)) ∧ step z 1=(!c) ∧ run z 2 1=(c && !step y 2) := by
  have g : Station (HiddenTile.Relay.put y 0 c) c := by
    constructor <;> simp [HiddenTile.Relay.put,h.guard,h.high,h.twin]
  have a : step (HiddenTile.Relay.put y 0 c) 2=step y 2 := by
    simp [step,HiddenTile.Relay.put]
  have q := g.execute
  rw [a,show HiddenTile.Relay.put y 0 c (-2)=y (-2) by simp [HiddenTile.Relay.put]] at q
  exact q

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store
