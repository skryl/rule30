import Rule30.QueueDialFreshStation
import Rule30.QueueDialWakeTravel

/-! A positive exhaustion alarm. A first-contact bit and a finite count of pulses from the previous marker suffice. The alarm uses no rear width or silence interval. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
open Pulse (Word)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "meter" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 800000

variable (p : CTS.Program) (w : Word)

/-- The new station takes a pulse from the preceding contact. All
data at this side arrive with the same delay, including that pulse. -/
def report (a s : Nat) (old : Option Bool) (m d : Nat) :=
  a<m ∧ station p w s m ∧ seen p w m s=false ∧
    Wake.train (Wake.wire p w a (m/2)) (Wake.clock s (m/2)) (Wake.factor old) d ∧
    Wake.carry p w (s+d) m=true

theorem receive (n m d : Nat) (e : Wake.mark p w n < m) :
    Wake.train (Wake.wire p w (Wake.mark p w n) (m/2)) (Wake.clock (Gauge.age p w n) (m/2))
        (Wake.factor (Wake.last p w n)) d ↔ d=Gauge.front p w n*2 := by
  rw [Wake.heard p w _ _ _ _ _ (by omega)]
  have h := Wake.stroke p w n 0 1 d
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at h
  exact h

theorem test (n m d : Nat) :
    report p w (Wake.mark p w n) (Gauge.age p w n) (Wake.last p w n) m d ↔
      flow p w n=[] ∧ m=index p w n ∧ d=Gauge.front p w n*2 := by
  constructor
  · rintro ⟨a,h,v,g,c⟩
    have r := (receive p w n m d a).mp g
    subst d
    have u := (answer p w n).mp ⟨m,by omega,⟨h.1,(prior p w m _).mp v⟩,c⟩
    exact ⟨u,unique p w _ _ _ (Wake.entry p w n) h (fresh p w n u).1,rfl⟩
  rintro ⟨u,rfl,rfl⟩
  obtain ⟨h,v,c⟩ := fresh p w n u
  have a := after p w n
  exact ⟨a,h,v,(receive p w n _ _ a).mpr rfl,c⟩

theorem early (n m d : Nat) (g : w≠[])
    (u : report p w (Wake.mark p w n) (Gauge.age p w n) (Wake.last p w n) m d) :
    Wake.clock (Gauge.age p w n) (m/2)+d < 1+Gauge.age p w n+Gauge.front p w n*4 := by
  obtain ⟨_,rfl,rfl⟩ := (test p w n m d).mp u
  have f := Skate.ready p w g
  have t := Skate.closer p w (Gauge.rank p w n+1)
    (Nat.le_trans (by decide : 12≤(2:Nat)^4)
      (Nat.pow_le_pow_right (by decide) (by unfold Gauge.rank;omega)))
  rw [←identify,Nat.pow_succ,←Gauge.front] at t
  unfold Wake.clock
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
