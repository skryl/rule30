import Rule30.TrackSpoolSpindlePortalClock

/-!
Arbitrary-duration operation of the unbounded Compass register with
one generated stop. Every 32 ticks the same stack gains one phase.
The source supplies i pulses in total, with no bound on i or the
number of times each layer can turn.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

open HeadPilot (q)

def prep (r : Nat) := 480*r+458
def initial (r : Nat) := Ruler.frame HeadPilot.flat (prep r)
def visit (s : Nat) := 32*s+23
def value (r s : Nat) := 15*(r+1)+s
def atVisit (x : Tape) (n s : Nat) := live x n (visit s)

structure Loaded (x : Tape) (n i : Nat) (b : Bool) (r : Nat) : Prop extends Active x n i b where
  west : ∀j,j<0 → live x n 0 j=initial r j

variable {x : Tape} {n i r s d : Nat} {b : Bool}

theorem origin (s r : Nat) : Ruler.frame (initial r) (visit s)=q.stream (value r s) := by
  rw [initial,←Ruler.add,HeadPilot.reference]
  rw [show prep r+visit s=32*value r s+1 by unfold prep visit value;omega]

theorem Loaded.seen (g : Loaded x n i b r) (l : visit s≤date i) :
    ∀j,j<0 → atVisit x n s j=q.stream (value r s) j := by
  rw [←origin]
  exact g.before g.west (flatDrive (t:=prep r) (by unfold prep;omega)) l

theorem negative (j : Nat) : q.tap j<q.source ∧ q.source=(-2:Int) := by
  have e := q.geometry j
  exact ⟨by omega,rfl⟩

theorem Loaded.stride (g : Loaded x n i b r) (j m : Nat)
    (l : visit (s+2^j*m)≤date i) :
    atVisit x n (s+2^j*m) (q.tap j) =
      (atVisit x n s (q.tap j) ^^ decide (m%2=1)) := by
  have a := negative j
  rw [g.seen l _ (by omega),g.seen (s:=s) (by unfold visit at *;omega) _ (by omega),
    value,←Nat.add_assoc,q.stride,value]

theorem Loaded.period (g : Loaded x n i b r) (j : Nat) (l : visit (s+d)≤date i) :
    q.matchesAt (atVisit x n (s+d)) (atVisit x n s) j=true ↔ 2^j ∣ d := by
  have a := negative j
  rw [←q.period (value r s),q.band,q.band]
  exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun h => by
    rw [g.seen l _ (by omega),g.seen (s:=s) (by unfold visit at *;omega) _ (by omega),
      value,←Nat.add_assoc,value]

theorem Loaded.carry (g : Loaded x n i b r) (j m : Nat)
    (l : visit s≤date i) (v : value r s=2^j*m) :
    q.clear j (atVisit x n s)=true ∧ atVisit x n s (q.tap j)=decide (m%2=1) := by
  have a := negative j
  rw [g.seen l _ (by omega),v,q.active]
  refine ⟨?_,rfl⟩
  have u := (q.reset _ j).mpr (show 2^j ∣ value r s from ⟨m,v⟩)
  rw [q.blank] at u ⊢
  exact ⟨(g.seen l _ (by omega)).trans u.1,
    fun k lo hi => (g.seen l _ (by omega)).trans (u.2 k lo hi)⟩


end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
