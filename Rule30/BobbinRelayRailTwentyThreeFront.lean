import Rule30.BobbinRelayRailTwentyThree
import Rule30.BobbinRelayRailTwinLiveBoot

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short.Twin
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000

/-! A forward-moving pulse toggles the same two words on ordinary
Rule 30 ticks. This argument does not depend on an inverse read. -/

def front (t : Trace) (k : Nat) := (train t [] k).reverse

theorem len {t : Trace} (l : t.length=23) (k : Nat) :
    (train t [] k).length=23*k := by rw [train_len,l,List.length_nil,Nat.add_zero]

theorem front_len {t : Trace} (l : t.length=23) (k : Nat) :
    (front t k).length=23*k := by rw [front,List.length_reverse,len l]

private theorem fill_power (b : Bool) (k : Nat) :
    ∀ j<width, fillTrace (train u [] k) (plate b) j=plate (phase b k) j := by
  induction k with
  | zero => intro i _;cases b <;> rfl
  | succ k ih =>
    intro j l
    have z := fillLocalMany ih u j l
    have e (b : Bool) : fillTrace u (plate b) j=plate (!b) j := by
      have q := restore (!b) ⟨j,l⟩
      rw [Bool.not_not] at q
      exact q
    rw [e] at z
    have p : phase b (k+1)=!phase b k := by
      rw [phase_succ];cases b <;> simp [phase]
    rw [p]
    exact z

variable {x : Tape} {n k : Nat} {t : Trace} {b : Bool}

theorem forward (h : Future x n (front u k ++ t)) (w : Window x n width (plate b)) :
    Future x (n+width) (front v k) ∧ Future (steps x (23*k)) n t ∧
      Window (steps x (23*k)) n width (plate (phase b k)) := by
  obtain ⟨a,c⟩ := Live.split h
  have e : (train u [] k).length=23*k := len rfl k
  rw [e] at a c
  have p : Window (steps x (23*k)) n width (plate (phase b k)) := by
    have g : trace (steps x (23*k)) n (23*k)=train u [] k := by
      rw [At,e] at a;exact a
    intro j l
    change drop (steps x (23*k)) n j=_
    rw [Repeat.before,g,fillLocalMany (x:=drop x n) (y:=plate b) w _ j l]
    exact fill_power _ _ _ l
  have f := (cross a p).1
  refine ⟨?_,c,p⟩
  rw [Future,front,List.length_reverse,List.reverse_reverse,len (t:=v) rfl]
  rw [At,len (t:=v) rfl] at f
  exact f

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree
