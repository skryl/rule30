import Rule30.CompassQueueFlareRejoinClock

/-! The incoming 17-cell profile, together with the true tap
and its upper continuation, forms a complete parse band. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
open Pulse (Word)
open Fast (Clock Top)
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)

def packet (b : Bool) := 2^17*high b+9937
def field (b : Bool) := packet b>>>2
def body (b : Bool) := packet b>>>3

variable (w : Word) (m : Nat)

theorem packed : Top (run (board w m) (ticks w)) (Key.address (station w m))
    (packet (signal w)) := by
  intro i
  by_cases a : i<17
  · have h := (opening w m).2
    have e : packet (signal w)%2^17=Key.label (Key.index true) := by
      cases signal w <;> decide +kernel
    rw [←Center.word_bit (run (board w m) (ticks w)) (Key.address (station w m)) a,h,←e,Nat.testBit_mod_two_pow,
      decide_eq_true a,Bool.true_and]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 17≤i by omega)
  have e : packet (signal w)>>>17=high (signal w) := by
    cases signal w <;> decide +kernel
  rw [show Key.address (station w m)+↑(17+j:Nat)=pin w m+↑j by unfold pin Key.tap;omega,
    delivered w m j,←e,Nat.testBit_shiftRight]

theorem fieldOf : Top ((clock w m).row (count w)) (pos w m-15) (field (signal w)) := by
  have h := (packed w m).higher 2
  exact moving (t:=ticks w) (pos w m-15) (by unfold pos pin Key.tap;omega) h

theorem bodyOf : Top ((clock w m).row (count w)) (pos w m-14) (body (signal w)) := by
  have h := (packed w m).higher 3
  exact moving (t:=ticks w) (pos w m-14) (by unfold pos pin Key.tap;omega) h

set_option maxRecDepth 22000 in
set_option maxHeartbeats 12000000 in
private theorem period (b : Bool) : Ray.walk (field b) (2*2^18)=field b ^^^ 1 := by
  cases b <;> exact Fast.Film.verify (w:=40) (n:=20) (by decide +kernel)

theorem cut : (clock w m).tap 18=pos w m-15 :=
  locate (fieldOf w m) (period (signal w))

theorem live (b : Bool) : signal (input b)=b := by
  rw [signal,written]
  cases b <;> rfl

def contact (b : Bool) := run (board (input b) m) (ticks (input b))

theorem here (b : Bool) :
    Top (contact m b) (Key.address (26061+m)) (packet b) := by
  have g := packed (input b) m
  rw [place,live] at g
  exact g

theorem pair :
    Copy.flip (contact m false) (Key.tap (26061+m))=contact m true := by
  have p (b : Bool) : Key.Open (contact m b) (26061+m) true := by
    have h := opening (input b) m
    rw [place] at h
    exact h
  funext i
  rw [Copy.flip]
  by_cases l : i<Key.address (26061+m)
  · rw [if_neg (by unfold Key.tap;omega),Key.base (p false) _ l,Key.base (p true) _ l]
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=Key.address (26061+m)+↑k :=
    ⟨(i-Key.address (26061+m)).toNat,by omega⟩
  rw [here m false k,here m true k,show packet true=packet false ^^^ 2^17 by decide +kernel,
    Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rw [decide_eq_true (by unfold Key.tap at *;omega),Bool.xor_true]
  rw [decide_eq_false (by unfold Key.tap at *;omega),Bool.xor_false]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 6000000 in
theorem cross : Ray.walk (body false) 2048=body true :=
  Fast.Film.verify (w:=39) (n:=19) (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
