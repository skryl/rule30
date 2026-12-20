import Rule30.BobbinRelayRailTwinStageRaceGuardClearLow
import Rule30.BobbinRelayRailTwinStageRaceGuardClearHigh
import Rule30.BobbinRelayRailTwinStageRaceGuardSetLow
import Rule30.BobbinRelayRailTwinStageRaceGuardSetHigh
import Rule30.BobbinRelayRailTwinStageRaceRead

/-!
Both instructions preserve the full unbounded count, even at zero.
Each refreshes the marker to its selected value and exposes the same
arbitrary continuation on an ordinary tick.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


def bits (v : Bool) := if v then setBits else clearBits
def pad (w : Nat) (l r : Nat) (s : Tape) :=
  Rec.concat w.testBit l (Repeat.unscan (train pulse [] r) s)
def load (v : Bool) (s : Tape) := pad (bits v) 195 9 s

variable {x s : Tape} {n i w l r p : Nat} {a b : Bool}

theorem continueAt (k : 0<r) (d : drop x n=pad w l r s)
    (h : Primed x (n+l) pulse (15*(p+r)) (Turn.lead a)) :
    Primed (steps x (15*r)) (n+l) pulse (15*p) (Turn.lead a) ∧
    drop (steps x (15*r)) (n+l)=s := by
  refine ⟨consume k h,?_⟩
  have e := Renew.prefixTrain (r:=r) (AndWave.exactFront h) (by omega)
  rw [Repeat.before,e,Rec.split,d,pad,Rec.tail,Repeat.packed]

theorem advance (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (w : Window x n 195 (bits b).testBit) :
    Primed x (n+195) pulse (15*(i+9)) (Turn.lead b) := by
  cases b <;> cases a
  · exact ClearLow.active hn h w
  · exact ClearHigh.active hn h w
  · exact SetLow.active hn h w
  · exact SetHigh.active hn h w

theorem execute (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=load b s) :
    Primed (steps x 135) (n+195) pulse (15*i) (Turn.lead b) ∧
    drop (steps x 135) (n+195)=s := by
  have w : Window x n 195 (bits b).testBit := fun j hj => (congrFun d j).trans (if_pos hj)
  exact continueAt (r:=9) (w:=bits b) (by decide) d (advance hn h w)

theorem reread (hn : 2≤n) (h : Primed x (n+1) pulse (15*i) (Turn.lead a))
    (d : drop x (n+1)=load b s) (k : Nat) (l : k≤i) :
    steps x (135+15*k) (n+195)=(k != i) := by
  have f := AndWave.exactFront (execute (by omega) h d).1
  rw [show n+1+195=n+195+1 by omega] at f
  have z := forward_sample f l
  rw [run_eq] at z
  rw [steps_add]
  exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
