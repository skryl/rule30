import Rule30.LampStopOctaveWakeZero

/-!
Two separate causal tests on the wake continuation. One changes
the source wake at the start of the first receiver. The other
changes the next digit at contact with the five-cell receiver.
The ordinary loaded orbit uses neither intervention.
-/
namespace Rule30.LampStop.Octave.WakeZero
open Grid.Revisit.PhaseCounter.Fork.Wake
open Grid.Revisit.PhaseCounter.Fork.Wake.Half
  (clock size detail Full time parity Input Armed start)
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open Ruler (frame)

variable {x : Row} {j : Int} {k : Nat} {d u : Bool}

theorem digit (h : Full x j (time k) (parity k) d u)
    (z : Strip x (j-5) 5 24) :
    frame x (time k) (j-4)=parity (k/2) := by
  rw [show j-4=j-5+↑(1:Nat) by omega,contact h z 1 (by decide)]
  cases parity (k/2) <;> decide

theorem write (h : Full x j (time k) (parity k) d u)
    (z : Strip x (j-5) 5 24) (b : Bool) :
    frame (put (frame x (time k)) (j-4) b) 22 (j-5)=(u && !parity k && !b) := by
  let y := put (frame x (time k)) (j-4) b
  have f : Strip y j (size (parity k) d u) (detail (parity k) d u) := by
    intro i l
    rw [show y=put _ _ _ from rfl,put,if_neg (by omega)]
    exact h.2 i l
  have g : Strip y (j-5) 5 (inlet b) := by
    intro i l
    unfold y
    rw [put]
    by_cases a : i=1
    · subst i
      rw [if_pos (by omega)]
      cases b <;> decide
    rw [if_neg (by omega),contact h z i l]
    exact (by decide : ∀r b : Bool,∀i : Fin 5,i.val≠1 →
      (inlet r).testBit i.val=(inlet b).testBit i.val) _ _ ⟨i,l⟩ a
  exact (active f g).2

private theorem wakeActive (h : Armed x j (parity k) d)
    (z : Strip x (j-269-5) 5 (phase (34*k))) (b : Bool) :
    frame (put x (j+33) b) (229-start (parity k)+22) (j-269-5)=
      (b && decide (k%4=0)) := by
  let y := put x (j+33) b
  let t := 229-start (parity k)
  have w := h.write b
  have g : Strip y (j-269-5) 5 (phase (34*k+0)) := by
    intro i l
    unfold y
    rw [put,if_neg (by omega),Nat.add_zero]
    exact z i l
  have e (i : Nat) :
      phase (34*k+i)<2^5 ∧ HiddenFollow.Phase.eff (phase (34*k+i))=edge (34*k+i) ∧
      ∀q : Fin 4,HiddenFollow.Phase.eff q.val=clock (start (parity k)+i) →
      HiddenTile.tick (2^5*q.val+phase (34*k+i))%2^5=phase (34*k+(i+1)) := by
    have r := stable (34*k+i)
    have a := (Grid.Revisit.PhaseCounter.Fork.Wake.Half.phase k).1
    rw [Nat.add_assoc,clock,show (34*k+i)%68=(start (parity k)+i)%68 by omega] at r
    exact r
  have a := (Rule30.LampStop.Octave.Half.Band.idle (c:=fun i => edge (34*k+i))
    (vAt:=fun i => phase (34*k+i)) (u:=fun i => clock (start (parity k)+i))
    (t:=t) (by decide) e g w.1).1
  dsimp only [t] at a
  rw [(Grid.Revisit.PhaseCounter.Fork.Wake.Half.phase k).2.2,atTime] at a
  rw [Ruler.add,(active w.2 a).2]
  by_cases f : k%4=0
  · simp [f,parity,show k%2=0 by omega,show k/2%2=0 by omega]
  by_cases p : k%2=1
  · simp [parity,p,f]
  simp [parity,show k/2%2=1 by omega,f]

theorem wake (a : Input x j k d)
    (w : Strip x (j-269) 269 Grid.Revisit.PhaseCounter.Fork.Wake.Half.plate)
    (z : Strip x (j-269-5) 5 24) (b : Bool) :
    frame x (34*k) (j+33)=d ∧
    frame x (time k+22) (j-269-5)=(d && decide (k%4=0)) ∧
    frame (put (frame x (34*k)) (j+33) b) (229-start (parity k)+22) (j-269-5)=
      (b && decide (k%4=0)) := by
  obtain ⟨h,v⟩ := a.arm w
  have q := (Rule30.LampStop.Octave.Half.Band.idle (vAt:=phase)
    (by decide) stable z v).1
  exact ⟨h.raw.2,out (Grid.Revisit.PhaseCounter.Fork.Wake.Half.transfer w a) z,
    wakeActive h q b⟩

end Rule30.LampStop.Octave.WakeZero
