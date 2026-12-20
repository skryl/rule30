import Rule30.BobbinRelayRailTwinStageRaceOpposedBranch
import Rule30.BobbinRelayRailTwinStageRaceGuardAlarm

/-!
The retained value is consumed by actual decrement instructions until
the next underflow. A separate trial changes only the generated port,
selecting either of the two underflow times on the same initial input.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


def down := Guard.Stable.stream (fun _ => false) 0
def sample (j : Nat) := 515+1275*j
def ray (n j : Nat) := n+717+1816*j
def site (n j : Nat) : Int := -202-↑n-541*↑j

theorem recurrence : down=Guard.pairLoad false false down := by
  have e : ∀j,Guard.Stable.stream (fun _ => false) j=down := fun _ => rfl
  exact (Guard.Stable.grouped (fun _ => false) 0).trans
    (congrArg (Guard.pairLoad false false) (e _))

variable {x : Tape} {n i j r : Nat} {a : Bool}

theorem runDown (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=down) (l : r≤i) :
    Primed (steps x (1275*r)) (n+1816*r) pulse
      (15*(i-r)) (Turn.lead ((r==0) && a)) ∧
    drop (steps x (1275*r)) (n+1816*r)=down := by
  induction r with
  | zero => exact ⟨h,d⟩
  | succ r ih =>
    obtain ⟨p,u⟩ := ih (by omega)
    have z := Guard.write (by omega) p (u.trans recurrence) (by
      simp [Guard.valid,Bool.toNat];omega)
    rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc,
      show i-(r+1)=Guard.updated (i-r) false false by rw [(Guard.effect _).1];omega,
      show (r+1==0)=false by simp,Bool.false_and]
    exact z

theorem readDown (hn : 2≤n) (h : Primed x (n+713) pulse (15*i) (Turn.lead a))
    (d : drop x (n+713)=down) (l : r≤i) :
    steps x (1275*r+3) (ray n r)=(r==i) := by
  obtain ⟨u,e⟩ := runDown (by omega) h d l
  have z := Guard.alarm (by omega) u (e.trans recurrence)
  rw [←steps_add,show n+713+1816*r+4=ray n r by unfold ray;omega] at z
  rw [z]
  by_cases q : r=i
  · subst r;simp
  rw [beq_eq_false_iff_ne.mpr (show i-r≠0 by omega),beq_eq_false_iff_ne.mpr q]
  rfl

theorem coordinate (n r : Nat) : ↑(sample r)-↑(ray n r)=site n r := by
  unfold sample ray site
  omega

theorem audible (hn : 2≤n) (p : 3≤i)
    (h : Joint (steps x 2) n i j a) (d : drop x n=supply down)
    (l : r≤value i j a) :
    Rule30.run (row x) (sample r) (site n r)=(r==value i j a) := by
  obtain ⟨u,e⟩ := transfer hn p h d
  have z := readDown hn u e l
  rw [←steps_add,show 512+(1275*r+3)=sample r by unfold sample;omega,←run_eq] at z
  rw [←coordinate]
  simpa only [atTime,Cascade.frame,Int.zero_add] using z

theorem diagnostic (hn : 2≤n) (p : 3≤i)
    (h : Joint (steps x 2) n i j a) (d : drop x n=supply down)
    (v : Bool) (l : r≤selected i a v) :
    Rule30.run (Rec.trial (row x) 2 (2-↑n) v) (sample r-2) (site n r)=(r==selected i a v) := by
  obtain ⟨u,e⟩ := trial hn p h d v
  have z := readDown hn u e l
  rw [←steps_add,show 510+(1275*r+3)=sample r-2 by unfold sample;omega] at z
  have t := Rec.placed x n 2 v (sample r) (ray n r) (by unfold sample;omega)
  rw [coordinate,Rec.edited,run_eq _ 2,run_eq] at t
  exact t.symm.trans z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed
