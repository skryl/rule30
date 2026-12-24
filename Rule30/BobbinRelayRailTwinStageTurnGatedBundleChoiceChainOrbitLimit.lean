import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSource

/-! Align the finite chains at the tick-28 entrance of their first stage. Adding another stage then preserves the entire earlier half-line. Each cell of the resulting tape needs only a finite number of stages. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

variable (f : Tape → Tape) (n : Nat)

def age (k : Nat) := 28+2715*k

def part (k : Nat) := steps (build f n k (seed 1)) (age k)

def bound (n k : Nat) := stop n (k+1)+130

theorem stable (k q : Nat) (h : q<bound n k) :
    part f n (k+1) q=part f n k q := by
  rw [part,build,show age (k+1)=age k+2715 by unfold age;omega]
  exact restored _ _ _ _ q h

theorem extendsTo {k m q : Nat} (h : q<bound n k) (l : k≤m) :
    part f n m q=part f n k q := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [←Nat.add_assoc,stable _ _ _ _ (by unfold bound stop at *;omega),ih]

def tape : Tape := fun q => part f n (q/21796) q

theorem agrees (r q : Nat) (h : q<bound n r) :
    tape f n q=part f n r q := by
  rcases Nat.le_total r (q/21796) with l|l
  · exact extendsTo f n h l
  exact (extendsTo f n (by unfold bound stop;omega) l).symm

theorem visible (r t q : Nat) (h : q<21926) :
    steps (tape f n) t (stop n r+q)=
      steps (build f n r (seed 1)) (age r+t) (stop n r+q) := by
  rw [through (agrees f n r) t _ (by unfold bound stop;omega),part,←steps_add]

def initial := Double.config (tape f n) n

theorem east (z : Int) (h : ↑(n+407 : Nat)<z) : initial f n z=false := by
  rw [initial,Double.config,RingScan.blank _ _ (by omega)]

theorem coordinates (r t q : Nat) (h : q<21926) :
    Rule30.run (initial f n) t (↑t+407-21796*↑r-↑q)=
    steps (build f n r (seed 1)) (age r+t) (stop n r+q) := by
  rw [initial,Double.translate,←visible _ _ _ _ _ h,←run_eq]
  dsimp only [atTime,Cascade.frame,stop]
  congr 1;omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
