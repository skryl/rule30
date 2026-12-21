import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDigitLow0
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDigitLow1
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDigitLow2
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDigitLow3
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDigitHigh0
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDigitHigh1
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDigitHigh2
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDigitHigh3

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Each complete group of four Q pulses becomes one live 48-tick pulse. A programmable choice of one residual bit survives indefinitely many transfers.
-/

namespace Field.Crystal.Digit
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

variable {q : Which}

theorem works (q : Which) (hr : r<4) : Works q r := by
  have h : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  cases q
  · rcases h with rfl|rfl|rfl|rfl
    · exact low0
    · exact low1
    · exact low2
    exact low3
  rcases h with rfl|rfl|rfl|rfl
  · exact high0
  · exact high1
  · exact high2
  exact high3

theorem launch (hn : 2≤n) (h : input x n i) (d : drop x n=load q s) :
    live (steps x (delay q)) (n+width q) (i/4) (bit q i) ∧
      drop (steps x (delay q)) (n+width q)=s := by
  have f : input x n (4*(i/4)+i%4) := by rw [show 4*(i/4)+i%4=i by omega];exact h
  have e := execute (works q (r:=i%4) (by omega)) hn f d
  rwa [show bit q (i%4)=bit q i from by cases q <;> simp [bit] <;> omega] at e

theorem relay (hn : 2≤n) (h : input x n i) (d : drop x n=load q stock) (k : Nat) :
    live (steps x (delay q+54*k)) (n+width q+82*k) (i/4) (bit q i) ∧
    drop (steps x (delay q+54*k)) (n+width q+82*k)=stock := by
  obtain ⟨p,u⟩ := launch hn h d
  rw [steps_add]
  exact repeatCell (by omega) p u k

theorem report (hn : 2≤n) (h : input x n i) (d : drop x n=load q stock)
    (k : Nat) (l : j≤i/4) :
    steps x (delay q+54*k+(48*j+95)) (n+width q+82*k-1)=
      (!bit q i || decide (j<i/4)) := by
  rw [steps_add]
  exact Crystal.report (by omega) (relay hn h d k).1 l

end Field.Crystal.Digit

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
