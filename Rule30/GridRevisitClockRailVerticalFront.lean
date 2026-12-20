import Rule30.GridRevisitClockRailVerticalAlarm
import Rule30.Odometer

/-!
A launched front must disagree with the idle continuation at a
known point west of the column. It follows that the column itself
has changed. This reasoning needs no phase or time selection by
the observer.
-/
namespace Rule30.Grid.Revisit.ClockRail.Vertical
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 40000
set_option maxRecDepth 40000

variable {s n d i k t r q : Nat} {y : Row} {b : Bool}

def Clear (z : Row) (e : Nat) := ∀j : Int,j≤↑e → z j=blank (j-↑e)
variable {e a : Nat} {z : Row}

theorem tail (j : Nat) : Race.tail j=idle 0 j := by
  have p := congrFun (material 0 (by decide)) j
  have u : idle 15=idle 0 := by funext i;rw [idle,idle,←phase 15]
  exact p.trans (congrFun u _)

theorem clear (h : Launch y s n d i b) (l : e+n=s+d) : Clear (Rule30.run y d) e := by
  intro j g
  let v := (↑e-j).toNat
  have p := congrFun (h.openEast (2*d)).2.2 v
  rw [drop,view _ _ _ _ (by omega),
    show ↑(s+2*d:Nat)+↑d-↑(2*d+n+v:Nat)=j by unfold v;omega,tail] at p
  rw [p,blank,idle,idle]
  rw [show v%713=(-(j-↑e)%713).toNat%713 by unfold v;omega]

theorem prior (h : Clear z e) (j : Int) (u : j+↑t≤↑e) :
    Rule30.run z t j=Rule30.run blank t (j-↑e) := by
  induction t generalizing j with
  | zero => exact h j (by omega)
  | succ t ih =>
    rw [Rule30.run,Rule30.run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      show j-1-↑e=j-↑e-1 by omega,show j+1-↑e=j-↑e+1 by omega]

theorem wall (h : Clear z e) (v : ∀u≤t,Rule30.run z u (-↑a)=Rule30.run blank u (-↑a-↑e))
    (j : Int) (g : j≤ -↑a) : Rule30.run z t j=Rule30.run blank t (j-↑e) := by
  induction t generalizing j with
  | zero => exact h j (by omega)
  | succ t ih =>
    by_cases l : j= -↑a
    · rw [l];exact v _ (by omega)
    have p (x : Int) (m : x≤ -↑a) := ih (fun u r => v _ (by omega)) x m
    rw [Rule30.run,Rule30.run,step,step,p _ (by omega),p _ (by omega),p _ (by omega),
      show j-1-↑e=j-↑e-1 by omega,show j+1-↑e=j-↑e+1 by omega]

theorem disturbed (h : Launch y s n d i b) (l : e+n=s+d)
    (c : e+a+date i b k+q+1=713*k) :
    Rule30.run (Rule30.run y d) (date i b k) (-↑a-↑q)≠
      Rule30.run blank (date i b k) (-↑a-↑q-↑e) := by
  let t := date i b k
  let r := 2*(d+t)+1
  have u := (h.openEast r).low k
  rw [←steps_add,view _ _ _ _ (by unfold r t;omega),run_add,
    show ↑(s+r:Nat)+↑(d+date i b k:Nat)-↑(r+n+713*k-1:Nat)= -↑a-↑q by unfold r;omega] at u
  rw [u,blank_run,idle,←phase,show date i b k%15=0 by rw [show_date];omega,
      show (((↑(date i b k):Int)-(-↑a-↑q-↑e))%713).toNat%713=712 by omega]
  decide +kernel

end Rule30.Grid.Revisit.ClockRail.Vertical
