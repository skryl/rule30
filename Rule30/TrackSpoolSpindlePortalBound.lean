import Rule30.TrackSpoolSpindlePortalBoard

/-!
A common blank exterior suffices. Retain just the rays a complete
addressed operation could use by the worst-case deadline. Both the
width and the total run time are linear in the script length. Neither
bound depends on a live branch, a count, or the register preload.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Board
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
open HeadPilot (q)

def budget (v : List Op) := 15*v.length+24
def extent (v : List Op) := cut v+31+4*budget v
def finite (v : List Op) (a : Bool) (r : Nat) : Tape :=
  fun i=>if i≤extent v then name v a r i else false
def start (v : List Op) (a : Bool) (r : Nat) := RingScan.row (finite v a r)
def localAt (v : List Op) (a : Bool) (r t : Nat) :=
  live (finite v a r) (cut v) (Restart.delay v+t)
def stage (v : List Op) (a : Bool) (r s : Nat) := localAt v a r (visit s)

variable {i r s j : Nat} {a b : Bool} {v : List Op}

theorem maxCount (v : List Op) (u : Restart.State) :
    (Restart.finish v u).1≤u.1+v.length := by
  induction v generalizing u with
  | nil => simp [Restart.finish]
  | cons o v ih =>
    have c : (o.eval u).1≤u.1+1 := by
      rcases u with ⟨i,b⟩
      cases o with
      | basic cmd =>
        rcases cmd with ⟨s,t⟩
        cases s <;> cases t <;> simp [Restart.Op.eval,Grid.Revisit.ClockRail.Machine.step] <;> omega
      | test p => cases p <;> cases e : Restart.bit i <;> simp [Restart.Op.eval,e]
      | add p => cases p <;> cases b <;> simp [Restart.Op.eval]
    rw [Restart.finish,List.length_cons]
    have := ih (o.eval u)
    omega

theorem latest (v : List Op) (a : Bool) : date (Board.count v a)≤budget v := by
  have l : Board.count v a≤v.length := by simpa [Board.count] using maxCount v (0,a)
  unfold date age budget;split <;> omega

theorem cost (v : List Op) :
    extent v≤1876*v.length+149 ∧ Restart.delay v+budget v≤1290*v.length+28 := by
  have h : Restart.span v≤1816*v.length ∧ Restart.age v≤1275*v.length := by
    induction v with
    | nil => simp [Restart.span,Restart.age]
    | cons o v ih =>
      cases o <;> simp only [Restart.span,Restart.age,List.length_cons,List.map_cons,
        List.sum_cons,Restart.Op.width,Restart.Op.ticks] at * <;> omega
  unfold extent cut Restart.delay budget;omega

theorem boundary (v : List Op) (a : Bool) (r : Nat) (z : Int)
    (e : z< -↑(extent v) ∨ 0<z) : start v a r z=false := by
  unfold start RingScan.row finite
  split
  · rfl
  rw [if_neg (by omega)]

theorem independent (v : List Op) (a b : Bool) (r : Nat) :
    start v a r (-2)=a ∧ ∀z,z≠ -2 → start v a r z=start v b r z := by
  have q : 2≤extent v := by unfold extent;omega
  constructor
  · change finite v a r 2=a
    rw [finite,if_pos q,(input v a b r).1]
  intro z e
  unfold start RingScan.row finite
  split
  · rfl
  split
  · exact (input v a b r).2 _ (by omega)
  rfl

theorem retained (v : List Op) (a : Bool) (r t : Nat) (z : Int)
    (l : -↑(4*budget v:Nat)≤z) :
    localAt v a r t z=live (installed v a r) (cut v) t z := by
  have u : ∀k≥ -↑(extent v),start v a r k=RingScan.row (name v a r) k := by
    intro k c
    unfold start RingScan.row finite
    split
    · rfl
    rw [if_pos (by omega)]
  rw [localAt,live,live,installed,rowShift,←Ruler.add]
  exact Ruler.same u _ _ (by unfold extent;omega)

theorem fit (l : visit (s+2^j)≤date (Board.count v a)) :
    -↑(4*budget v:Nat)≤q.tap (j+1) := by
  have z := latest v a
  have d := (q.e.bounds (q.i+(j+1))).2
  change q.e.distance (q.i+(j+1))<2*(2*2^(4+(j+1))) at d
  rw [Nat.pow_add,Nat.pow_succ] at d
  change -↑(4*budget v:Nat)≤(0:Int)-↑(q.e.distance (q.i+(j+1)))
  have := Nat.two_pow_pos j
  unfold visit at l
  omega

end Board

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
