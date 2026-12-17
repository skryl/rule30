import Rule30.ClockAlarmTail
import Rule30.ClockSelectorFinite

/-!
The equal-score bit controls a finite list of gates. Both branches
use the same layout, pin position, alarm location and program.
A low final value opens the alarm. The source has a prescribed
finite running time and needs the promise that the score is at least
the chosen threshold.
-/
namespace Rule30.ClockAlarm
open Ruler (frame)
open ClockSelector (Code address encode pin date blocks)
open ForwardLoom.Weave (score Script width)

def finish (w : Script) (k : Nat) (g : Code) := date w k+313+312*g.length
def ray (g : Code) : Int := -456*↑g.length
def output (w : Script) (k : Nat) (v : Bool) (g : Code) :=
  Forward.eval (Forward.finite g) (decide (score w v=k)) g.length

def seed (w : Script) (k : Nat) (v : Bool) (g : Code) :=
  install (encode w k v g) (ray g) (finish w k g)
def input (w : Script) (k : Nat) (g : Code) :=
  address w k - place (ray g) (finish w k g)

variable {w : Script} {k : Nat} {v : Bool}

theorem ready (h : k≤score w v) (g : Code) :
    Train (frame (encode w k v g) (finish w k g)) (ray g) (output w k v g) := by
  have on : pin w k v (398+↑(width (blocks w k))+957)=v := by simp [pin,address]
  have f := ClockSelector.handoff (ClockSelector.enter on h) (Forward.finite g)
  change Forward.Ready (frame (encode w k v g) (date w k+313)) 0
    (decide (score w v=k)) (Forward.compile (Forward.finite g)) at f
  have e := Forward.execution _ f g.length
  have same : (fun i => Forward.compile (Forward.finite g) (i+g.length))=(fun _ => 2) := by
    funext i
    rw [Forward.compile,Forward.finite,List.getElem?_eq_none (by omega)]
    rfl
  rw [same] at e
  rw [finish,Ruler.add]
  constructor
  · intro i hi
    rw [frame,show ray g+↑i+↑(312*g.length:Nat)=
          0-144*↑g.length+↑i by unfold ray; omega]
    exact e.reg i hi
  intro r i hi
  rw [frame,show Forward.reader.start (ray g) r+↑i+↑(312*g.length:Nat) =
        Forward.reader.start (0-144*↑g.length) r+↑i by unfold ray Packet.Machine.start;omega]
  exact e.tape r i hi

theorem at_phase (w : Script) (k : Nat) (g : Code) : finish w k g%12=0 := by
  have := ClockSelector.reset w k
  unfold finish
  omega

theorem aligned (g : Code) : (ray g)%456=0 := by unfold ray;omega

theorem alarm (h : k≤score w v) (g : Code) :
    Rings (seed w k v g) ↔ output w k v g=false :=
  detects (ready h g) (aligned g) (at_phase w k g)

theorem when (h : k≤score w v) (g : Code) :
    (output w k v g=false → First (seed w k v g) (deadline (finish w k g))) ∧
    (output w k v g=true → ∀ t, ¬Hit (run (seed w k v g) t) 0) :=
  valid_result (ready h g) (aligned g) (at_phase w k g)

theorem steps (h : k≤score w v) (g : Code) (i : Nat) (hi : i≤g.length) :
    let u := date w k+313+312*i
    run (seed w k v g) u (-456*↑i+↑u-place (ray g) (finish w k g)) =
      Forward.eval (Forward.finite g) (decide (score w v=k)) i := by
  dsimp only [seed]
  rw [intact _ _ _ _ _ (by unfold seam ray;omega)]
  exact ClockSelector.execute w k v g h i

end Rule30.ClockAlarm
