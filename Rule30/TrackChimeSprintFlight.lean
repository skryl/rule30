import Rule30.TrackChimeSprintClock

namespace Rule30.TrackChime.Sprint
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 2500000

/-! Any sufficiently large distance, with no congruence or
copy-selection requirement. Shorten a prefix of the hops by one
cell each. Total duration is unchanged. -/

def hops (d : Nat) := (d+D-1)/D
def trim (d : Nat) := D*hops d-d
def rest (d : Nat) := hops d-trim d-1
def elapsed (d j : Nat) := Q*hops d+1048576*j+13732
def west (d j : Nat) (y : Row) :=
  prepare near (trim d) (prepare far (rest d) (load (finish j) y))

theorem budget (d : Nat) (l : D*D≤d) :
    trim d<D ∧ D≤hops d ∧ trim d+rest d+1=hops d ∧
      (D-1)*trim d+D*rest d+D=d := by
  unfold rest trim hops D at *
  omega

theorem monotone {d e : Nat} (l : d≤e) : hops d≤hops e := by
  unfold hops D
  omega

theorem rate (d : Nat) (l : D*D≤d) :
    1000*d≤437*(Q*hops d) ∧ 436*(Q*hops d)≤1000*d := by
  unfold hops D Q at *
  omega

variable {x y z : Row} {b : Bool} {d j t : Nat} {r : Int}

theorem flight (l : D*D≤d) (s : j<2)
    (g : Courier.Port (view (run x t) r) (west d j y) b) :
    Courier.Port (view (run x (t+elapsed d j)) (r-↑d)) y b := by
  have a := travel (n:=trim d) (y:=prepare far (rest d) (load (finish j) y)) near g
  have u := travel far a
  have v := travel (n:=1) (y:=y) (finish j) u
  obtain ⟨f,p,h,w,_⟩ := geometry
  obtain ⟨q,k⟩ := endTime s
  rw [f,p,h,w,q,k,Nat.mul_one,Nat.mul_one] at v
  have z := budget d l
  rw [show t+Q*trim d+Q*rest d+(Q+1048576*j+13732)=t+elapsed d j by
        unfold elapsed Q;omega,
      show r-↑((D-1)*trim d:Nat)-↑(D*rest d:Nat)-↑D=r-↑d by
        omega] at v
  exact v

def row (d j : Nat) (y : Row) (b : Bool) (east : Row) :=
  Courier.initial (west d j y) b east

theorem single (d j : Nat) (y east : Row) (i : Int) :
    row d j y false east i≠row d j y true east i ↔ i=4 :=
  Courier.only _ _ _

theorem unedited (l : D*D≤d) (s : j<2) (y east : Row) (b : Bool) :
    Courier.Port (view (run (row d j y b east) (elapsed d j)) (-↑d)) y b := by
  have v : Courier.Port (view (run (row d j y b east) 0) 0) (west d j y) b := by
    rw [run,show view (row d j y b east) 0=row d j y b east by funext i;rw [view,Int.zero_add]]
    exact Courier.startup ..
  have a := flight l s v
  rw [Nat.zero_add,Int.zero_sub] at a
  exact a

end Rule30.TrackChime.Sprint
