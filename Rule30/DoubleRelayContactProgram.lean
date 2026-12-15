import Rule30.DoubleRelayContactAlarm

/-!
A two-counter transfer for arbitrary natural inputs. Every DECJZ
takes two ticks. A positive exit starts an INC Y lasting 510 ticks.
The zero exit enters halt exactly at the first stationary match.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Contact
open Ruler

inductive PC where
  | test | addY | halt
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .test => .decX .addY .halt
  | .addY => .incY .test
  | .halt => .halt

def test (r y : Nat) : Config PC := ⟨.test,r,y⟩
def exit (r y : Nat) : Config PC := ⟨if r=0 then .halt else .addY,r-1,y⟩

theorem choose (r y : Nat) : Two.step program (test r y)=exit r y := by
  cases r <;> rfl

theorem pay (r y : Nat) : Two.step program (exit (r+1) y)=test r (y+1) := rfl

inductive Accepted : Config PC → Row → Prop
  | opening {x r m y} (h : Ready x r m y) : Accepted (test r y) (place x r)
  | middle {x r m y} (h : Ready x r m y) : Accepted (exit r y) (run (place x r) 2)

def sim : Two.Realizes program alarm where
  Rel := Accepted
  finish := by
    intro c x h done
    cases h with
    | opening h => contradiction
    | @middle x r m y h =>
      cases r
      · exact ⟨0,h.contact.2.2⟩
      contradiction
  advance := by
    intro c x h active
    cases h with
    | @opening x r m y h =>
      refine ⟨2,by decide,?_,fun j hj => h.first.2 j (by omega)⟩
      rw [choose]
      exact .middle h
    | @middle x r m y h =>
      cases r with
      | zero => exact False.elim (active rfl)
      | succ r =>
        refine ⟨510,by decide,?_,?_⟩
        · rw [pay,←run_add,show 2+510=512 by rfl,go]
          exact .opening h.step
        intro j hj
        rw [←run_add]
        exact h.first.2 _ (by omega)

theorem initial (r y : Nat) : sim.Rel (test r y) (seed r y) :=
  Accepted.opening (prepared r y)

theorem station (r y : Nat) :
    alarm.fires (run (seed r y) (512*r+2)) ∧
    ∀ t<512*r+2, ¬alarm.fires (run (seed r y) t) := (prepared r y).first

theorem sum (r y i : Nat) (le : i≤r) :
    sim.Rel (test (r-i) (y+i)) (run (seed r y) (512*i)) ∧
    sim.Rel (exit (r-i) (y+i)) (run (seed r y) (512*i+2)) := by
  have h := (prepared r y).iter i le
  rw [seed,run_add,posted _ _ _ le]
  exact ⟨Accepted.opening h,Accepted.middle h⟩

theorem terminal (r y : Nat) :
    sim.Rel ⟨.halt,0,y+r⟩ (run (seed r y) (512*r+2)) := by
  have g := (sum r y r (Nat.le_refl _)).2
  rw [Nat.sub_self] at g
  exact g

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Contact
