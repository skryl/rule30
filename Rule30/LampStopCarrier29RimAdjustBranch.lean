import Rule30.LampStopCarrier29RimAdjustTrigger

/-! A 481-ray receiver distinguishes a fresh carry from either on-time marker.
The physical result selects another independent bank on the same orbit. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Adjust.Trigger
open Rearm (Machine West preload prep)
open Pair.Twist (Command)

def wait := march 1 5567
def plate := prep head 481 train
def transfer (d : Bool) (s : RingScan.Tape) := mount d (preload wait (plate s))

variable {x : Row} {n k : Nat} {d : Bool} {s : RingScan.Tape} {a : List Command}

theorem incoming (h : Machine x n k (mount d (preload wait s))) :
    Shows (frame x 5567) (n+7789) (signal (high d k) (low d k)) ∧
    West (frame x 5567) (n+7789)=s := by
  obtain ⟨e,r⟩ := controlled h
  constructor
  · by_cases z : high d k=0
    · rw [signal,if_pos z]
      rw [z,Nat.mul_zero,Nat.add_zero] at e
      exact e.emit
    rw [signal,if_neg z]
    intro i l
    simp only [march,List.length_map,List.length_range] at l ⊢
    rw [List.getElem_map,List.getElem_range,Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
    exact (e.prior _ (by omega)).trans (mode_congr (by omega))
  have f : Shows x (n+7789) wait := by
    intro i l
    simp only [wait,march,List.length_map,List.length_range] at l ⊢
    rw [List.getElem_map,List.getElem_range]
    exact e.prior _ (by omega)
  have g := Rearm.release (by omega : 2≤n+7789) f r
  rw [show wait.length=5567 by simp [wait,march]] at g
  exact g

def test (d : Bool) (k : Nat) := decide (k+d.toNat<2)

theorem branch (d : Bool) (k : Nat) : decide (high d k=0)=test d k := by
  unfold test high odd
  by_cases h : k%2=1
  · cases d <;> simp [h] <;> omega
  cases d <;> simp [h] <;> omega

theorem gate (h : Machine x n k (transfer d s)) :
    Pair.Signal (frame x 5940) (n+8270) 0 0 (some (test d k)) ∧
    West (frame x 5940) (n+8270)=s := by
  obtain ⟨a,e⟩ := incoming (s:=plate s) h
  obtain ⟨g,z⟩ := Rearm.section_run (by omega) a e (route (high d k) (low d k))
  rw [show train.length=373 by simp [train,Rearm.carrier],←Ruler.add] at g z
  rw [branch] at g
  exact ⟨⟨rfl,by omega,by rw [Ruler.origin];exact g⟩,z⟩

def place (d : Bool) (a : List Command) (s : RingScan.Tape) :=
  transfer d (Return.body a s)
def elapsed (a : List Command) := 6572+2839*a.length
def span (a : List Command) := 9184+3918*a.length

theorem deliver (h : Machine x n k (place d a s)) :
    Machine (frame x (elapsed a)) (n+span a) (Return.code (Return.tally (test d k) a)) s := by
  obtain ⟨f,e⟩ := gate (s:=Return.body a s) h
  have g := Return.runBank (by omega) f e
  rw [←Ruler.add,show 5940+(632+2839*a.length)=elapsed a by unfold elapsed;omega,
    show n+8270+(914+3918*a.length)=n+span a by unfold span;omega] at g
  exact g

def operation (d : Bool) (a : List Command) : Rearm.Select.Word where
  size := span a
  time := elapsed a
  action k := Return.code (Return.tally (test d k) a)
  install := place d a
  run := deliver

theorem together (h : Machine x n k (place d a s)) :
    Edge x (n+7789) 1 (5567+58*high d k) (burst (low d k)) ∧
    Machine (frame x (elapsed a)) (n+span a) (Return.code (Return.tally (test d k) a)) s :=
  ⟨(controlled (s:=preload wait (plate (Return.body a s))) h).1,deliver h⟩

end Adjust.Trigger
end Rule30.LampStop.Carrier29.Rim
