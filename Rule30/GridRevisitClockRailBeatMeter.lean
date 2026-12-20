import Rule30.GridRevisitClockRailBeatData
import Rule30.GridRevisitClockRailParityQuint
import Rule30.GridRevisitClockRailParityInput

/-!
An ordinary parity program controls the end of the stationary beat.
The loader uses only the raw program, its length and one input cell.
At the first 101, the tick number encodes the quotient by two and
another fixed physical cell exposes the remaining information.
-/
namespace Rule30.Grid.Revisit.ClockRail.Beat.Meter
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open LampStop.Quint
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8200

open Parity (Op Safe value even)
variable {v : List Op} {a : Bool} {t : Nat}

def delay (v : List Op) := 352+645*v.length
def width (v : List Op) := 521+905*v.length
def blocks (v : List Op) := (5*delay v+75)/60
def offset (v : List Op) := width v+60*blocks v-1-delay v
def board (v : List Op) (a : Bool) :=
  Parity.install (offset v) (Parity.code v (Parity.Quint.enter stock)) a
def result (v : List Op) (a : Bool) := value a.toNat v
def duration (v : List Op) (a : Bool) := 5*(result v a/2)+4
def base (v : List Op) := delay v+180*blocks v+52
def date (v : List Op) (a : Bool) := base v+60*(result v a/2)

theorem fit (v : List Op) : 5*delay v+16≤60*blocks v := by unfold blocks;omega

theorem deliver (h : Safe a.toNat v) (j : Nat) :
    let x := steps (snapshot (board v a) (offset v+j)) (delay v)
    Digit.Ready x (j+width v) (result v a/2) 4 (even (result v a)) ∧
      drop x (j+width v)=stock := by
  have z := Parity.through (offset v) h (Parity.Quint.enter stock) j
  have u := Parity.Quint.start z.1 z.2.1 z.2.2
  rw [←steps_add,show 4+645*v.length+348=delay v by unfold delay;omega,
    show j+22+905*v.length+499=j+width v by unfold width;omega] at u
  exact u

theorem ready (h : Safe a.toNat v) :
    Station (board v a) (offset v) (width v) (delay v) (blocks v) (duration v a) := by
  refine ⟨?_,by have := fit v;unfold offset;omega,fit _⟩
  intro j
  obtain ⟨w,d⟩ := deliver h j
  exact ⟨by unfold width;omega,⟨_,_,_,rfl,w⟩,d⟩

theorem timing (v : List Op) (a : Bool) :
    due (delay v) (blocks v) (duration v a)=date v a := by
  unfold due duration date base;omega

theorem first (h : Safe a.toNat v) :
    sees (board v a) (date v a) ∧ ∀t<date v a,¬sees (board v a) t :=
  timing v a ▸ (ready h).first

theorem heartbeat (h : Safe a.toNat v) (q : t<date v a+2) :
    Rule30.run (board v a) t 0=clock (delay v) t :=
  (ready h).quiet (by rw [timing];exact q)

theorem port (h : Safe a.toNat v) :
    Rule30.run (board v a) (date v a) 4=data (result v a/2) (even (result v a)) := by
  rw [←timing]
  exact (ready h).dataAt (fun j => (deliver h j).1) rfl

theorem pin (v : List Op) (a : Bool) : board v a (↑(offset v)-2)=a :=
  Parity.origin _ _ _

theorem same (v : List Op) (a b : Bool) (i : Int) (h : i≠↑(offset v)-2) :
    board v a i=board v b i := Parity.shared _ _ _ _ _ h

theorem east (v : List Op) (a : Bool) (i : Int) (h : ↑(offset v)-2<i) :
    board v a i=false := by rw [board,Parity.install,if_neg (by omega),if_neg (by omega)]

end Rule30.Grid.Revisit.ClockRail.Beat.Meter
