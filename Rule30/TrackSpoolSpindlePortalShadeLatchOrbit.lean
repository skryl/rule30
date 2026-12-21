import Rule30.TrackSpoolSpindlePortalShadeLatchScript

/-!
The generated pair and every subsequent two-bit state appear
as literal Rule 30 cells on a single finite patch. Input records
can change one at a time with a common processor.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Latch
variable {x s : Tape} {n i j k t l w d r : Nat} {a b : Bool} {v : Trace}
variable {q : State}
variable {g u : List Op} {swap : Bool} {z : List Bool}
open Grid.Revisit.ClockRail.Machine

def size (m : Nat) (g : List Op) := site m g+5
def crop (z : List Bool) (swap : Bool) (g : List Op) : Tape :=
  fun j=>if j<size z.length g then source z swap g j else false
def board (z : List Bool) (swap : Bool) (g : List Op) := RingScan.row (crop z swap g)
def cell (z : List Bool) (swap : Bool) (g : List Op) (t j : Nat) :=
  Rule30.run (board z swap g) t (↑t-↑j)

theorem finite (z : List Bool) (swap : Bool) (g : List Op) (j : Int)
    (h : j≤ -↑(size z.length g) ∨ 0<j) : board z swap g j=false := by
  rw [board,RingScan.row]
  split
  · rfl
  rw [crop,if_neg (by omega)]

def hardware (m : Nat) (swap : Bool) (g : List Op) :=
  Repeat.unscan (pulse.take 4)
    (Binary.Field.late m (install swap (program g (fun _=>false))))

theorem record (z : List Bool) (swap : Bool) (g : List Op) (j : Nat)
    (l : 22+j<size z.length g) :
    board z swap g (-↑(22+j:Nat))=Binary.Field.deck z (hardware z.length swap g) j := by
  rw [board,Cadence.tape,crop,if_pos l]
  have d : drop (source z swap g) 22=Binary.Field.deck z (hardware z.length swap g) := by
    unfold source Renew.adapter
    rw [show 22=3+19 by rfl,Rec.split,Rec.tail,Rec.tail,Binary.Field.loaded,
      Binary.Field.prepared]
    rfl
  exact congrFun d j

theorem same (z : List Bool) (swap : Bool) (g : List Op) :
    ∀j<size z.length g,crop z swap g j=source z swap g j :=
  fun _ h=>if_pos h

theorem clip (l : j<size z.length g) :
    cell z swap g t j=steps (source z swap g) t j := by
  have h := through (same z swap g) t _ l
  conv at h => lhs; rw [←run_eq,atTime,Cascade.frame,Int.zero_add]
  exact h

theorem first (z : List Bool) (swap : Bool) (g : List Op) :
    let t := age z.length+141
    let j := base z.length+177
    cell z swap g t j=(!(inputState z).lo) ∧ cell z swap g t (j+1)=(inputState z).hi := by
  dsimp only
  rw [clip (by unfold size site;omega),clip (by unfold size site;omega)]
  have p := loaded z swap g
  exact ⟨p.1,p.2.1⟩

theorem sizeAt (m : Nat) (g u : List Op) :
    site m g+4<size m (g++u) ∧ date m (g++u)=date m g+ticks u := by
  have h := splitCode g u (fun _=>false)
  unfold size site date
  omega

theorem actual (z : List Bool) (swap : Bool) (g u : List Op) :
    let n := site z.length g
    let t := date z.length g
    let p := reached z swap g
    cell z swap (g++u) t n=p.lo ∧ cell z swap (g++u) t (n+4)=p.hi := by
  have h := (sizeAt z.length g u).1
  dsimp only
  rw [clip (by omega),clip h]
  exact raw (visit z swap g u)

end Latch
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
