import Rule30.BobbinRelayRailTwinStageFiveBreakLive
import Rule30.BobbinRelayRailTwinStageRenewStock

/-!
Two independent input sites generate the control at tick one.
The same oscillator register and observation schedule then give
10 forever or a missing low after a prescribed number of cycles.
This is a scheduled moving read of a finite controller.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five.Break
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

def initial (p q : Bool) (m : Nat) :=
  Rec.concat (Renew.header p q).testBit 3 (Repeat.unscan [hot] (supply m))
def clock (j : Nat) := 3+23*j
def site (j : Nat) : Int := -5-12*↑j

theorem pins (p q : Bool) (m : Nat) :
    initial p q m 0=(!p) ∧ initial p q m 1=(!q) ∧
    drop (initial p q m) 2=drop (initial true true m) 2 := by
  refine ⟨?_,?_,?_⟩
  · cases p <;> cases q <;> rfl
  · cases p <;> cases q <;> rfl
  funext i
  cases i with
  | zero => cases p <;> cases q <;> rfl
  | succ i => rw [drop,drop,initial,initial,Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega)]

theorem entry (p q : Bool) (m : Nat) :
    steps (initial p q m) 1 2=(p && q) ∧ drop (steps (initial p q m) 1) 3=supply m := by
  have h : trace (steps (initial p q m) 1) 3 1=[hot] := by
    rw [show (3:Nat)=1+2 by decide,trace]
    change [state (push (initial p q m)) (1+2)]=_
    rw [Growth.decode]
    cases p <;> cases q <;> rfl
  refine ⟨by cases p <;> cases q <;> rfl,?_⟩
  rw [Repeat.before,h,initial,Rec.tail,Repeat.packed]

theorem contact (p q : Bool) (m : Nat) : Rule30.run (row (initial p q m)) 1 (-1)=(p && q) := by
  have h := (entry p q m).1
  rw [←run_eq] at h
  exact h

theorem signal (p q : Bool) (m j : Nat) :
    Rule30.run (row (initial p q m)) (clock j) (site j)=visible m j (p && q) := by
  obtain ⟨a,d⟩ := entry p q m
  have z := live (n:=2) (by decide) d j
  rw [a,←steps_add,show 1+elapsed j=clock j by unfold elapsed clock;omega,←run_eq] at z
  rw [show site j=↑(clock j)-↑(2+offset j) by unfold clock offset site;omega]
  simpa only [atTime,Cascade.frame,Int.zero_add] using z

theorem diagnostic (p q v : Bool) (m j : Nat) :
    Rule30.run (Rec.trial (row (initial p q m)) 1 (-1) v) (elapsed j) (site j)=visible m j v := by
  have z := replaceLive (n:=2) (by decide) (entry p q m).2 v j
  have u := Rec.placed (initial p q m) 2 1 v (clock j) (2+offset j) (by unfold clock;omega)
  rw [show clock j-1=elapsed j by unfold clock elapsed;omega,
    show ↑(clock j)-↑(2+offset j)=site j by unfold clock offset site;omega,
    Rec.edited,run_eq _ 1,run_eq] at u
  exact u.symm.trans z

theorem firstMiss (p q : Bool) (m : Nat) :
    (∀j≤4*m,Rule30.run (row (initial p q m)) (clock j) (site j)=(j%2==0)) ∧
    Rule30.run (row (initial p q m)) (clock (4*m+1)) (site (4*m+1))=(p && q) ∧
    ((∀j,Rule30.run (row (initial p q m)) (clock j) (site j)=(j%2==0)) ↔
      (p && q)=false) := by
  have early (j : Nat) (l : j≤4*m) :
      Rule30.run (row (initial p q m)) (clock j) (site j)=(j%2==0) := by
    rw [signal,visible,decide_eq_false (by omega)]
    simp
  have atMiss : Rule30.run (row (initial p q m)) (clock (4*m+1)) (site (4*m+1))=(p && q) := by
    rw [signal,visible,show (4*m+1)%2=1 by omega,decide_eq_true (by omega)]
    simp
  refine ⟨early,atMiss,fun h => ?_,fun h j => ?_⟩
  · have z := h (4*m+1)
    rw [atMiss,show (4*m+1)%2=1 by omega] at z
    exact z
  rw [signal,h];simp [visible]

theorem common (m : Nat) : ∃b l,0<l ∧ ∀p q,Repeats (initial p q m) b l := by
  let x := initial true true m
  have a := recurring (n:=2) (by decide) (entry true true m).2 1
  have b := recurring (n:=2) (by decide) (entry true true m).2 0
  rw [←steps_add,show 2+3+35*(4*m+1)+4=2+3+35*(4*m)+4+35 by omega] at a
  rw [←steps_add] at b
  obtain ⟨u,l,hl,_,r⟩ := Renew.periodic (by unfold elapsed;omega) (by decide) (a.trans b.symm)
  refine ⟨u+2,l,hl,?_⟩
  intro p q i hi
  have e (j : Nat) (le : 2≤j) : initial p q m j=initial true true m j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    exact congrFun (pins p q m).2.2 k
  rw [e i (by omega),e (i+l) (by omega),r i (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five.Break
