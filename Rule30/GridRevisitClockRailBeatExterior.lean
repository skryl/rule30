import Rule30.GridRevisitClockRailBeatMeter

/-!
By adding at most three literal holds, all legal inputs share an
identical western half-line, including the receiver itself. Its
absolute phase is fixed across all program lengths. The eastern
exterior is blank. Padding never looks at arithmetic outcomes.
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

def holds (v : List Op) := 3*v.length%4
def align (v : List Op) := v++List.replicate (holds v) Op.hold
def west (j : Int) := bar 1 (24+(-j).toNat)
def load (v : List Op) (a : Bool) := board (align v) a

theorem idle (i n : Nat) :
    Safe i (List.replicate n Op.hold) ∧ value i (List.replicate n Op.hold)=i := by
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ,Safe,Parity.value]
    exact ⟨⟨trivial,ih.1⟩,ih.2⟩

theorem length (v : List Op) : (align v).length%4=0 ∧
    v.length≤(align v).length ∧ (align v).length≤v.length+3 := by
  rw [align,List.length_append,List.length_replicate,holds];omega

theorem safety (h : Safe a.toNat v) : Safe a.toNat (align v) :=
  (Parity.safe_append _ _ _).mpr ⟨h,(idle _ _).1⟩

theorem unchanged (v : List Op) (a : Bool) : result (align v) a=result v a := by
  rw [result,align,Parity.value_append,(idle _ _).2];rfl

theorem suffix (h : Safe a.toNat v) (j : Int) (l : j≤0) :
    board v a j=bar (delay v) (60*blocks v-(5*delay v+16)+(-j).toNat) := by
  have f := fit v
  have z := recover (ready h |>.launch 0 |>.feed)
  have e := congrFun z (60*blocks v-(5*delay v+16)+(-j).toNat)
  rw [drop,snapshot,
    show (↑(offset v+0:Nat)-
      ↑(0+width v+15+4*delay v+(60*blocks v-(5*delay v+16)+(-j).toNat):Nat):Int)
      =j by unfold offset;omega] at e
  exact e

theorem common (h : Safe a.toNat v) (j : Int) (l : j≤0) :
    load v a j=west j := by
  have f := fit (align v)
  have g : delay (align v)%12=4 := by have := (length v).1;unfold delay;omega
  rw [load,suffix (safety h) _ l,west,←rotate (delay _),
    show delay (align v)%3=1 by omega,bar,Stage.periodic,Stage.periodic,
    show (60*blocks (align v)-(5*delay (align v)+16)+(-j).toNat)%60=
      (24+(-j).toNat)%60 by omega]

theorem repeats (j : Int) (l : j≤0) : west (j-60)=west j := by
  unfold west bar Stage.periodic
  rw [show (24+(-(j-60)).toNat)%60=(24+(-j).toNat)%60 by omega]

theorem rhythm (h : Safe a.toNat v) (l : t<date (align v) a+2) :
    Rule30.run (load v a) t 0=normal (8+t) := by
  rw [load,heartbeat (safety h) l,clock,
    show delay (align v)%12=4 by have := (length v).1;unfold delay;omega]

end Rule30.Grid.Revisit.ClockRail.Beat.Meter
