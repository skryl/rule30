import Rule30.GridRevisitMajorityHigherShiftWordFront
import Rule30.GridRevisitMajorityHigherShiftWordDock

/-!
The control panel and the word may be wired separately.
Every first differing digit of two equal-sized words has its
own predetermined rightmost site in the original initial row.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Word
open LampStop.Borrow.Script (Job)
set_option maxHeartbeats 900000
set_option Elab.async false

def address (t r : Nat) (w : List Bool) (v : List Job) (k : Nat) :=
  origin t r w v-3-↑t-↑(4*r+4*k+3:Nat)
def Panel (x : Row) (t : Nat) (p : Int) (b : Bool) :=
  run x t (p-2)=true ∧ run x t (p-1)=(!b)

variable {x y : Row} {b : Bool} {u w z : List Bool} {r t : Nat} {v : List Job}

theorem aligned (t r : Nat) (v : List Job) (e : w.length=z.length) :
    origin t r w v=origin t r z v := by
  simp only [origin,target,deadline,finishAt,duration,age,e]

theorem Installed.location
    (h : Installed x b t r (u++false::w) v)
    (d : Installed y b t r (u++true::z) v)
    (e : w.length=z.length)
    (s : Panel x t (origin t r (u++false::w) v) b)
    (g : Panel y t (origin t r (u++true::z) v) b)
    (east : ∀i>origin t r (u++false::w) v-1-↑t,x i=y i) :
    Rightmost x y (address t r (u++false::w) v u.length) := by
  have q := aligned (w:=u++false::w) (z:=u++true::z) t r v (by simp [e])
  unfold Installed at h d
  rw [←q] at g d
  have c := contactBound east (s.2.trans g.2.symm) (s.1.trans g.1.symm)
  rw [address,show 4*r+4*u.length+3=ray r u by unfold ray pairs age span;omega]
  exact initial h d c

end Rule30.Grid.Revisit.Majority.Higher.Shift.Word
