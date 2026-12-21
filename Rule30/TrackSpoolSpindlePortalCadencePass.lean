import Rule30.TrackSpoolSpindlePortalCadenceCarry

/-!
The gate writes either the rank or the site just west of it.
Every later paired launch has an empty interval all the way to
that target. An isolated edit of the gate output is still present
at the target at every such launch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Cadence.Scan
open HeadContact (Train Clear Reaches probe Stops reaches_iff stops_iff)

def target (e : Train) (i : Nat) := e.distance i + if e.distance i%2=0 then 1 else 0
def whereAt (e : Train) (i : Nat) := e.site-↑(target e i)
def age (e : Train) (i : Nat) := e.distance i/2+2
def start (e : Train) (i m : Nat) := e.phase (2^i*m)
def slot (e : Train) (i m : Nat) := e.spacing i*m
def done (e : Train) (i m : Nat) := Ruler.frame (start e i m) (age e i)
def swap (e : Train) (i m : Nat) : Row := fun z=>
  if z=whereAt e i then !(done e i m z) else done e i m z
def review (e : Train) (i m k : Nat) :=
  Ruler.frame (swap e i m) (slot e i k-(slot e i m+age e i))

variable {e : Train} {i m k : Nat} {x : Row} {s : Int}

theorem valid (e : Train) (i : Nat) :
    i<target e i ∧ target e i≤e.distance (i+1) ∧
    age e i≤2*e.spacing i := by
  have a := e.bounds i
  have b := e.increasing (show i<i+1 by omega)
  unfold target age;split <;> omega

theorem paired (e : Train) (i k : Nat) :
    Clear (start e i (2*k)) e.site (target e i) := by
  rw [start,←Nat.mul_assoc,←Nat.pow_succ]
  exact (e.clear (i+1) k).short (valid e i).2.1

theorem launched (e : Train) (i m : Nat) : start e i m e.site=true := e.pulse _

theorem clock (e : Train) (i m : Nat) :
    Ruler.frame e.seed (slot e i m)=start e i m := by
  rw [start,Train.phase,slot,Train.spacing,Nat.mul_assoc]

theorem before (e : Train) (i : Nat) (l : m+2≤k) :
    slot e i m+age e i≤slot e i k := by
  have h := Nat.mul_le_mul_left (e.spacing i) l
  have u := (valid e i).2.2
  rw [Nat.mul_add,Nat.mul_comm _ 2] at h
  unfold slot;omega

theorem persists (e : Train) (i : Nat) (l : m+2≤k) :
    Rightmost (review e i m k) (start e i k) (whereAt e i) := by
  have a : Rightmost (swap e i m) (done e i m) (whereAt e i) := by
    refine ⟨?_,fun z p=>by rw [swap,if_neg (by omega)]⟩
    rw [swap,if_pos rfl];cases done e i m (whereAt e i) <;> decide
  have h := Ruler.front a (slot e i k-(slot e i m+age e i))
  rw [done,←clock,←Ruler.add,←Ruler.add,←Nat.add_assoc,Nat.add_sub_cancel' (before e i l),clock] at h
  exact h

theorem again (e : Train) (i : Nat) (l : m+2≤2*k) :
    review e i m (2*k) e.site=true ∧
    Clear (review e i m (2*k)) e.site (target e i) := by
  have u := (persists e i l).2
  have t := (valid e i).1
  refine ⟨(u _ (by unfold whereAt;omega)).trans (launched e i (2*k)),?_⟩
  intro z a b
  rw [u _ a]
  exact paired e i k z a b

theorem decision (a : x s=true) (c : Clear x s i) (l : 0<i) :
    probe x s i=x (s-↑i) ∧
    (Stops x s i ↔ x (s-↑i)=true) ∧
    (Reaches x s (i+1) ↔ x (s-↑i)=false) := by
  rw [stops_iff a l,reaches_iff a]
  refine ⟨c.read a l,and_iff_right c,?_,?_⟩
  · intro g;exact g _ (by omega) (by omega)
  intro v z h u
  by_cases e : z=s-↑i
  · exact e.symm ▸ v
  exact c z (by omega) u

end Cadence.Scan

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
