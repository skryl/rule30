import Rule30.PentaHeddleRay
import Rule30.PentaHeddleLoop

/-! The stationary clock includes every tick from zero. A diagnostic
change at any transit site reverses its ultimate verdict. -/
namespace Rule30.Penta.Heddle
open Rotor.Front.Pair.Compass.Queue.Flare
open Pin.Passage (Verdict)
set_option Elab.async false

def due (n : Nat) := Pin.due (span n)
def movie (b : Bool) (n : Nat) := fun v => run (row b n) v 2
def change (b : Bool) (n t : Nat) := Pin.Passage.movie (row b n) t (position n t)

theorem ending (n : Nat) : position n (span n)=Pin.place (span n) := by
  unfold position launch;omega

theorem port (b : Bool) (n : Nat) :
    Pin.Port (run (row b n) (span n)) (Pin.place (span n)) := by
  have h := Pin.cover seed (span n) (-↑(span n))
  rw [←base,←ending] at h
  rw [←ending]
  constructor
  · intro i l
    rw [untouched _ _ _ _ (by omega)]
    exact h.1 _ l
  rw [←h.2]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases z : i<9
  · rw [Center.word_bit _ _ z,Center.word_bit _ _ z,untouched _ _ _ _ (by omega)]
  have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt z)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) r),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) r)]

theorem deliver (b : Bool) (n : Nat) :
    run (row b n) (span n) (Pin.place (span n))=b := by
  rw [←ending,←ray,physical _ _ _ (Nat.le_refl _),
    decide_eq_false (show span n%2≠1 by unfold span;omega)]
  simp

theorem oscillator (b : Bool) (n : Nat) : Verdict (movie b n) b (due n) := by
  have h := Pin.Passage.record (port b n) (Pin.ready _)
  rw [deliver] at h
  exact h

theorem opened (b : Bool) (n t : Nat) :
    Pin.Passage.Open (row b n) t (position n t) (span n-t) := by
  intro u l
  rw [show position n t-↑u-1=position n (t+u)-1 by unfold position;omega]
  exact center b n (t+u) (by omega)

theorem toggle (b : Bool) (n t : Nat) (l : t≤span n) :
    Verdict (change b n t) (!b) (due n) := by
  have a := Nat.add_sub_of_le l
  have c : position n t-↑(span n-t)=Pin.place (span n) := by
    rw [←ending];unfold position;omega
  have f : Pin.Fits (t+(span n-t)) (position n t-↑(span n-t)) := by
    rw [c,a];exact Pin.ready _
  have w : Pin.Port (run (row b n) (t+(span n-t))) (position n t-↑(span n-t)) := by
    rw [c,a];exact port b n
  have z := Pin.Passage.toggle w f (opened b n t)
  rw [c,a,deliver] at z
  exact z

theorem detects (b : Bool) (n : Nat) (l : 0<n) :
    (∃v,Pin.Passage.pair (movie b n) v) ↔ halts b n := by
  rw [(oscillator b n).detects,exact b n l]

theorem reverses (b : Bool) (n t : Nat) (l : 0<n) (h : t≤span n) :
    (∃v,Pin.Passage.pair (change b n t) v) ↔ ¬halts b n := by
  rw [(toggle b n t h).detects,exact b n l]
  cases b <;> decide

end Rule30.Penta.Heddle
