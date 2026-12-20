import Rule30.BobbinRelayRailTwinStageRaceGuardProgram

/-!
The cell adjacent to the XOR is high exactly when the attempted
instruction decrements zero. It sees both the live count and the
first command bit on the untouched orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


variable {x y s : Tape} {n i : Nat} {a b : Bool}

theorem alarm (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=load b s) :
    steps x 3 (n+4)=((i==0) && !b) := by
  obtain ⟨c,t⟩ := contact h d
  obtain ⟨_,f,g,_⟩ := copies hn (pair h).2 t
  have u : steps x 2 (n+4)=b := by
    have y : push x (n+2)=false := (congrFun t 1).trans (by cases b <;> rfl)
    have z : push x (n+3)=b := (congrFun t 2).trans (by cases b <;> rfl)
    have r : push x (n+4)=false := (congrFun t 3).trans (by cases b <;> rfl)
    change push (push x) (n+2+2)=_
    rw [push,r,z,y]
    simp
  change steps x 2 (n+2)=steps x 1 n at f
  change steps x 2 (n+3)=b at g
  change push (steps x 2) (n+2+2)=_
  rw [push,u,g,f,c]
  cases b <;> cases (i==0) <;> rfl

namespace Stable

def alarmTick (j : Nat) := 7+1275*j
def alarmSite (j : Nat) : Int := -19-541*↑j
def visible (f : Program) (j : Nat) :=
  Rule30.run (row (input f)) (alarmTick j) (alarmSite j)

def regular (f : Program) := ∀j, f (2*j)=false → f (2*j+1)=false

variable {f : Program} {j : Nat}

theorem visible_eq (h : safe f j) :
    visible f j=((count f j==0) && !f (2*j)) := by
  obtain ⟨u,d⟩ := run h
  have e := alarm (by unfold ray;omega) u (d.trans (grouped f j))
  rw [←steps_add,show tick j+3=alarmTick j by unfold tick alarmTick;omega,←run_eq] at e
  rw [visible,show alarmSite j=↑(alarmTick j)-↑(ray j+4) by unfold alarmSite alarmTick ray;omega]
  simpa only [atTime,Cascade.frame,Int.zero_add] using e

theorem alarm_iff (c : regular f) (h : safe f j) :
    visible f j=true ↔ ¬valid (count f j) (f (2*j)) (f (2*j+1)) := by
  rw [visible_eq h]
  cases e : f (2*j)
  · rw [c _ e]
    simp [valid,Bool.toNat]
  simp [valid,Bool.toNat]

theorem noEarlier (c : regular f) :
    safe f j ↔ ∀r,r<j → visible f r=false := by
  constructor
  · intro h r l
    have q := alarm_iff (j:=r) c (fun p g => h p (by omega))
    have e := h r l
    cases z : visible f r
    · rfl
    exact (q.mp z e).elim
  intro h r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro l
    have p := alarm_iff (j:=r) c (fun k v => ih k v (by omega))
    exact Classical.byContradiction (fun a => Bool.false_ne_true ((h r l).symm.trans (p.mpr a)))

theorem firstUnderflow (c : regular f) :
    ((∀r,r<j → visible f r=false) ∧ visible f j=true) ↔
      safe f j ∧ ¬valid (count f j) (f (2*j)) (f (2*j+1)) := by
  rw [←noEarlier c]
  exact and_congr_right (alarm_iff c)

theorem infinite (c : regular f) : (∀j,visible f j=false) ↔ ∀j,safe f j := by
  refine ⟨fun h j => (noEarlier c).mpr (fun r _ => h r),
    fun h j => (noEarlier c).mp (h (j+1)) j (by omega)⟩

end Stable
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
