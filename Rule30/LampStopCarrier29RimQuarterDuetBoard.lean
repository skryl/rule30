import Rule30.LampStopCarrier29RimQuarterDuetCue

/-! Installation behind an arbitrary earlier register program on fixed exteriors. The previous count chooses the number of rounds and the arithmetic command. -/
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
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet

open Output (Script)
def index := Register.Echo.port
open Rearm (Machine West preload)

def start (d : Bool) (s : State) :=
  preload (Threshold.wait d) (Rec.concat (word 136 s).testBit 11 fun _ => false)

def patch (v : List Bool) (u : Script) (d : Bool) (s : State) :=
  load v u d (start d s)

def row (v : List Bool) (u : Script) (d : Bool) (s : State) : Row := fun i =>
  if -↑(index v u+10:Nat)≤i then patch v u d s i else false

def age (v : List Bool) (u : Script) (d : Bool) := Output.time v u + base d

variable {x : Row} {n k r : Nat} {b d e : Bool} {s : State}

theorem receive (h : Machine x n k (mount d (start d s))) (l : lag d k=4*r) :
    Cue (frame x (base d)) (n+9717) r (odd k) (lowBit d k) s := by
  obtain ⟨_,a,z⟩ := attached (s:=start d s) h
  have p : Shows x (n+9717) (Threshold.wait d) := by
    intro i g
    have u : i<base d := by simpa [Threshold.wait] using g
    simp only [Threshold.wait,List.getElem_map,List.getElem_range]
    exact a.silent i (by unfold departure;omega)
  have g := Rearm.release (s:=Rec.concat (word 136 s).testBit 11 fun _ => false)
    (by omega) p z
  rw [show (Threshold.wait d).length=base d by simp [Threshold.wait]] at g
  apply cue a _ l
  intro i hi
  change West (frame x (base d)) (n+9717) i=_
  rw [g,Rec.concat,if_pos hi]

/-- Four consecutive counts, centered on a multiple of sixteen. -/
theorem digits (l : k+1=16*r ∨ k=16*r ∨ k=16*r+1 ∨ k=16*r+2) :
    lag false k=4*r ∧ lowBit false k=decide (16*r<k) := by
  simp [lag,lowBit,odd,halfUp]
  omega

variable (v : List Bool) (u : Script) (d : Bool) (s : State)

theorem blank (i : Int) (l : i< -↑(index v u+10:Nat)) : row v u d s i=false :=
  if_neg (by omega)

theorem stock (i : Int) (l : 19≤i) : row v u d s i=Carrier29.east 0 (i+1).toNat := by
  rw [row,if_pos (by omega),patch,load,Rearm.arm,if_neg (by omega),
    Carrier29.board,if_pos (by omega),Carrier29.tip,if_neg (by omega)]

theorem live (l : lag d (Output.value v u)=4*r) :
    Cue (frame (row v u d s) (age v u d)) (index v u) r
      (odd (Output.value v u)) (lowBit d (Output.value v u)) s := by
  have a : Cue (frame (patch v u d s) (age v u d)) (index v u) r
      (odd (Output.value v u)) (lowBit d (Output.value v u)) s := by
    rw [age,Ruler.add,Output.time,Ruler.add]
    exact receive (u.run (Rearm.arm_read _ _)) l
  have eq (i : Int) (hi : -↑(index v u+10:Nat)≤i) : row v u d s i=patch v u d s i :=
    if_pos hi
  have f := Ruler.same eq (age v u d)
  have g := a.reuse (y:=frame (row v u d s) (age v u d)) (fun i h => f i (by omega))
  have z := a.data.reads
  have id : read (frame (row v u d s) (age v u d)) (index v u)=s := by
    refine Eq.trans ?_ z
    simp only [read,f _ (show (-↑(index v u+10:Nat):Int) ≤ -↑(index v u+8:Nat) by omega),
      f _ (show (-↑(index v u+10:Nat):Int) ≤ -↑(index v u+9:Nat) by omega),f _ (Int.le_refl _)]
  rwa [id] at g

theorem outcome (l : lag d (Output.value v u)=4*r) :
    read (frame (row v u d s) (age v u d+464*r+44)) (index v u)=
      result (odd (Output.value v u)) (lowBit d (Output.value v u)) (rounds s r) := by
  rw [Ruler.add,Ruler.add]
  exact (live v u d s l).opened.finish

end Adjust.Quarter.Duet
end Rule30.LampStop.Carrier29.Rim
