import Rule30.CouplerInterruptPair
import Rule30.CouplerClimbAlarm

/-! Independent control of a later generated signal. The two
command bits leave the signal itself undisturbed on every branch. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Interrupt
open QueueVeto.Contact

variable {x : Row} {d : Int} {n : Nat} {c : Bool}

theorem Two.lowerCommand (h : Two x d) (a b : Bool) : Lower (command x d a b) d 0 := by
  intro i
  rw [command,if_neg (by omega),if_neg (by omega),h.next.lower]

theorem Two.alarmCommand (h : Two x d) (a : Bool) :
    Onset (three (command x d a a) d) (clocked a+1) ∧
    Onset (two (command x d a a) d) (clocked a+14) := by
  have f := (h.equalCommand a 0).1
  rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.add_zero] at f
  exact Ancestry.direct (h.lowerCommand a a) f (by cases a <;> decide)

theorem Two.vetoCommand (h : Two x d) (t : Nat) :
    ¬two (command x d true false) d t ∧ ¬three (command x d true false) d t := by
  apply quiet (h.lowerCommand true false) _ t
  intro u
  simpa using h.cancelCommand.1 0 u

theorem east (x : Row) (d : Int) (a b : Bool) (t : Nat) (i : Int) (l : d+106+↑t<i) :
    run (command x d a b) t i=run x t i := by
  apply light_cone
  intro j k _
  rw [command,if_neg (by omega),if_neg (by omega)]

theorem intact (x : Row) (d : Int) (a b : Bool) (n : Nat) :
    Climb.sample (command x d a b) d n=Climb.sample x d n :=
  east x d a b _ _ (by unfold Climb.edge;omega)

theorem armDecision (h : Climb.Arm x d n c) (k : 2≤n) (a b : Bool) :
    let event := a=b ∨ (a=false ∧ b=true ∧ Climb.sample x d n=c)
    ((∃ t, three (command x d a b) d t) ↔ event) ∧
    ((∃ t, two (command x d a b) d t) ↔ event) := by
  have s := two_remain (k:=0) h.installed (by omega)
  rw [show 16*0=0 by decide,run,show d+123*↑(0:Nat)=d by omega] at s
  dsimp only
  by_cases p : a=b
  · subst b
    obtain ⟨u,v⟩ := s.alarmCommand a
    exact ⟨iff_of_true ⟨_,u.1⟩ (.inl rfl),iff_of_true ⟨_,v.1⟩ (.inl rfl)⟩
  rcases show (a=false ∧ b=true) ∨ (a=true ∧ b=false) by
    cases a <;> cases b <;> simp_all with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa [s.passCommand] using h.detector
  exact ⟨iff_of_false (fun ⟨t,g⟩ => (s.vetoCommand t).2 g) (by simp),
         iff_of_false (fun ⟨t,g⟩ => (s.vetoCommand t).1 g) (by simp)⟩

end Interrupt
end Rule30.Coupler
