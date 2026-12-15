import Rule30.DoubleAnchor
import Rule30.DoublePortMaskRead

/-!
Two signed registers on a single Rule 30 orbit. Every instruction
returns the whole row, including the finite region below the port.
The fixed detector is checked on all ticks of the same trajectory.
-/
namespace Rule30.Double
open Rotor.Front.Pair.Compass Ruler
open Four.Signed (alarm)
open Switch (Strip)

def done (s : State) := s.b=0 ∧ s.c=0

namespace Compiler
open Mask
variable (c : Compiler) (m : Table) (s : State)

/-- Leftmost site of the 28-cell controller. -/
def position : Int := 80+↑(c.panel.extra+c.panel.low)-64*c.origin m s

theorem position_atTime (t : Int) :
    c.position m (atTime m s t)=c.position m s+64*t := by
  rw [position,position,origin,origin,first_atTime]
  omega

theorem position_eq : c.position m s-↑c.panel.low=↑(c.gap m s)-64*last m s := by
  have := span_eq m s
  unfold position origin gap
  omega

def install := world (c.terminal m s) (64*(-last m s))

theorem install_atTime (t : Int) :
    c.install m (atTime m s t)=world (c.terminal m s) (64*t-64*last m s) := by
  rw [install,terminal_atTime,last_atTime,show 64* -(last m s-t)=64*t-64*last m s by omega]

theorem launch (n : Nat) : run (c.install m s) (64*n)=c.install m (atTime m s n) := by
  rw [install_atTime,install,world.after,show 64* -last m s+↑(64*n:Nat)=64*↑n-64*last m s by omega]

theorem advance : run (c.install m s) 64=c.install m (Mask.step m s) := by
  simpa using c.launch m s 1

theorem forever (n : Nat) :
    run (c.install m s) (64*n)=c.install m (iterateSource (Mask.step m) s n) := by
  rw [launch,atTime_nat]

/-- At each launch all rays of the port, including its infinite blank
right exterior, are the ones selected by the current source state. -/
theorem full : Strip (c.install m s) (c.position m s-↑c.panel.low) (c.panel.word m s) := by
  rw [position_eq,install]
  by_cases a : 0≤last m s
  · obtain ⟨q,h⟩ := world.strip (c.terminal m s) (64*(-last m s)) (↑(c.gap m s)-64*last m s)
    have e := strip_after h (64*(last m s).toNat)
    rw [world.after,show 64* -last m s+↑(64*(last m s).toNat:Nat)=0 by omega,world.zero,
      show (c.gap m s:Int)-64*last m s+↑(64*(last m s).toNat:Nat)=↑(c.gap m s) by omega] at e
    have k : q=c.panel.word m s := by
      apply power_inj (n:=64*(last m s).toNat)
      rw [strip_unique e (c.terminal_strip m s),c.panel.steps,← atTime_nat,
        Int.toNat_of_nonneg a]
    rwa [← k]
  let n := (-last m s).toNat
  have e := strip_after (c.terminal_strip m s) (64*n)
  rw [← world.pos,show (↑(64*n:Nat):Int)=64* -last m s by unfold n;omega,
    show (c.gap m s:Int)+64* -last m s=↑(c.gap m s)-64*last m s by omega,
    c.panel.steps,← atTime_nat,atTime_add,
    show last m s+↑n=0 by unfold n;omega,atTime_zero] at e
  exact e

theorem controller : Strip (c.install m s) (c.position m s) (code m s) := by
  intro i
  rw [← c.panel.high m s,Nat.testBit_shiftRight,← c.full m s]
  congr 1
  omega

theorem all_ticks (t : Nat) : Report (run (c.install m s) t) (value m s t) := by
  rw [install,world.after,show 64* -last m s+↑t=↑t-64*last m s by omega]
  exact c.track _ _ _

theorem now : Report (c.install m s) s.tag := by
  simpa only [run,Int.natCast_zero,value,Int.zero_emod,Int.zero_ediv,
    if_true,atTime_zero] using c.all_ticks m s 0

theorem event (t : Nat) :
    alarm.fires (run (c.install m s) t) ↔
      ∃ n : Nat, t=64*n ∧ ((atTime m s n).b=0 ∨ (atTime m s n).c=0) := by
  rw [(c.all_ticks m s t).2]
  constructor
  · intro h
    unfold value at h
    split at h
    · refine ⟨t/64,by omega,?_⟩
      rw [show (t:Int)/64=↑(t/64:Nat) by omega,Ne,State.tag_eq_zero] at h
      by_cases z : (atTime m s ↑(t/64:Nat)).b=0
      · exact Or.inl z
      exact Or.inr (Classical.byContradiction fun k => h ⟨z,k⟩)
    contradiction
  rintro ⟨n,rfl,h⟩
  rw [show (↑(64*n:Nat):Int)=64*↑n by omega,value_launch]
  intro e
  exact h.elim ((State.tag_eq_zero _).mp e).1 ((State.tag_eq_zero _).mp e).2

theorem joint (t : Nat) :
    both.fires (run (c.install m s) t) ↔
      ∃ n : Nat, t=64*n ∧ (atTime m s n).b=0 ∧ (atTime m s n).c=0 := by
  rw [both.signal,(c.all_ticks m s t).1]
  constructor
  · intro h
    unfold value at h
    split at h
    · rw [show (t:Int)/64=↑(t/64:Nat) by omega] at h
      exact ⟨t/64,by omega,(State.tag_three _).mp h⟩
    contradiction
  rintro ⟨n,rfl,h⟩
  rw [show (↑(64*n:Nat):Int)=64*↑n by omega,value_launch,State.tag_three]
  exact h

/-- The flag wires enter a physical gate, including on first and
consecutive reports. The output is low exactly on joint zero. -/
theorem branch (h : s.tag≠0) :
    (c.install m s 9=false ↔ s.b=0) ∧ (c.install m s 10=false ↔ s.c=0) ∧
    (run (c.install m s) 1 9=false ↔ s.b=0 ∧ s.c=0) := by
  obtain ⟨a,f⟩ := (c.now m s).enabled h
  refine ⟨?_,?_,?_⟩
  · rw [← s.tag_b,← f]
    cases j : c.install m s 9 <;> cases k : c.install m s 10 <;> simp [flags,j,k]
  · rw [← s.tag_c,← f]
    cases j : c.install m s 9 <;> cases k : c.install m s 10 <;> simp [flags,j,k]
  rw [show run (c.install m s) 1=Rule30.step (c.install m s) from rfl,(gate a).2,
    both.signal,(c.now m s).1,State.tag_three]

def simulation : Simulation (Mask.step m) done both where
  Rel s x := x=c.install m s
  finish := by
    rintro s _ rfl h
    exact ⟨0,(c.joint _ _ _).mpr ⟨0,rfl,by simpa using h⟩⟩
  advance := by
    rintro s _ rfl h
    refine ⟨64,by decide,c.advance _ s,?_⟩
    intro j hj a
    obtain ⟨n,e,g⟩ := (c.joint _ _ _).mp a
    rw [show n=0 by omega,Int.natCast_zero,atTime_zero] at g
    exact h g

theorem halts :
    Halts (Mask.step m) done s ↔ both.eventually (c.install m s) :=
  (c.simulation m).correct (c:=s) (x:=c.install m s) rfl

theorem decidable_alarm :
    jointAtOrAfter m s 0=true ↔ both.eventually (c.install m s) := by
  rw [joint_future,← halts]
  simp only [Halts,done,State.tag_three]

end Compiler
end Rule30.Double
