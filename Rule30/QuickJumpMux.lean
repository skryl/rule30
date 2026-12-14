import Rule30.QuickJumpRail
import Rule30.QuickRelayRun

/-!
The receiver uses just two schedules of length twelve. They agree
at ten of the twelve clock ticks. Their second entries record the
masked values of the right cell, which are the same for both possible
incoming signals. After twelve ticks the first instruction will have
the chosen polarity.
-/
namespace Rule30.Quick.Seven.Jump
open Decade (Rail Schedule packed Accepts)
open Return (Safe)
open Dispatch

def control (s : Bool) : Schedule := fun j =>
  (((if s then 0xc30 else (0xc14:Nat))).testBit j,
    ((if s then 0xfff else (0xfd7:Nat))).testBit j)

def selectWord (s : Bool) (x : Nat) := Decade.word x (control s) 12

abbrev Clean (x : Nat) := ∀ b : Bool, ¬ ∀ i : Fin 8,
    x.testBit i.val=(if b then (120:Nat) else 28).testBit i.val

set_option maxRecDepth 10000 in
private theorem table : ∀ s p : Bool,
    (∀ i : Fin 12,
      let z := Decade.word (front p) (control s) i.val
      ((control s i.val).1||z.testBit 0)=((control s i.val).1||(control s i.val).2) ∧ Clean z) ∧
    Safe (selectWord s (front p)) ∧
    Feed.Relay.test (selectWord s (front p)) 5 (read s p)=true := by decide +kernel

variable {x : Nat} {p : Bool}

theorem steer (h : Agree x (front p) 25) (s : Bool) : Accepts x (control s) 12 := by
  intro i hi
  have f := Decade.agree (x:=x) (y:=front p) (n:=25-i) (t:=i) (control s)
    (by rw [show 25-i+i=25 by omega];exact h)
  unfold Decade.Matches
  rw [f 0 (by omega)]
  exact ((table s p).1 ⟨i,hi⟩).1

theorem before (h : Agree x (front p) 25) (s : Bool) (r : Rail)
    (i : Nat) (hi : i<12) :
    Clear (run (Decade.start r (control s) 12 x) i) := by
  rw [(steer h s).run _ _ (by omega)]
  have f := Decade.agree (x:=x) (y:=front p) (n:=25-i) (t:=i) (control s)
    (by rw [show 25-i+i=25 by omega];exact h)
  intro b m
  apply ((table s p).1 ⟨i,hi⟩).2 b
  intro j
  have a := m j
  rw [Decade.east,f _ (by omega)] at a
  exact a

theorem chosen (h : Agree x (front p) 25) (s : Bool) :
    Safe (selectWord s x) ∧ Feed.First (Return.start (selectWord s x)) 5 (read s p) := by
  have v : Agree (selectWord s x) (selectWord s (front p)) 13 :=
    Decade.agree (t:=12) (control s) h
  have w : Feed.Relay.Same (Return.start (selectWord s x))
      (Return.start (selectWord s (front p))) 13 := by
    intro j hj
    rw [Return.start,Return.start,state,state]
    split
    · rfl
    exact v _ (by omega)
  exact ⟨w.safe (by decide) (table s p).2.1,
    w.report (by decide) (table s p).2.1 (table s p).2.2⟩

end Rule30.Quick.Seven.Jump
