import Rule30.CopperGuardReelStopFlow

/-! The double miss returns an actual high on the third attempt.
Earlier successful inputs do not need any further test. -/
namespace Rule30.Copper.GuardReel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000
open GuardReed
open Packet (Has evolve)
open Plan.Packed (join)

namespace Stop

open Packet (agree)
variable {x : Row} {A : Int} {a b : Bool}

theorem secondCode (g : Gate x A true true) :
    ∃z : Bool,Has (run (run x 13) 11) A 8 (nextCode z) := by
  have w : ∀q : Fin 512,∃z : Bool,
      agree 8 (output (withHead 838) 28 q.val 11 >>> 7) (nextCode z)=true := by
    decide +kernel
  obtain ⟨q,d⟩ := extend (t:=11) (m:=15) (headedBits g.head g.code) 9 (by decide)
  obtain ⟨z,v⟩ := w q
  refine ⟨z,Packet.Has.replace (n:=8) ?_ (Nat.le_refl _) v⟩
  intro i l
  rw [Nat.testBit_shiftRight]
  have r := d (7+i) (by omega)
  rw [show A-18+↑(11:Nat)+↑(7+i:Nat)=A+↑i by omega] at r
  exact r

theorem cancelWord (g : Gate x A true true) :
    word (run (run (run x 13) 11) 11) (A-7) 8=136 := by
  have w : ∀z : Bool,∀q : Fin 16,
      output (withHead (nextCode z)) 26 q.val 11 % 256=136 := by decide +kernel
  obtain ⟨z,h⟩ := secondCode g
  obtain ⟨q,d⟩ := extend (t:=11) (m:=8) (headedBits (secondHead g).1 h) 4 (by decide)
  rw [show A-18+↑(11:Nat)=A-7 by omega] at d
  exact (extract d (Nat.le_refl _)).trans (w z q)

theorem cancelHead (g : Gate x A true true) :
    Head (run (run (run x 13) 11) 11) A ∧ run (run (run x 13) 11) 11 A=true := by
  have y := crop (run (run (run x 13) 11) 11) (A-7) 7
  have r := word_bit (run (run (run x 13) 11) 11) (A-7) (show 7<8 by decide)
  rw [cancelWord g] at y r
  rw [show A-7+↑(7:Nat)=A by omega] at r
  exact ⟨⟨(rejectHead (secondHead g).1 (secondHead g).2).1,y.symm⟩,r.symm⟩

def turn (a b : Bool) : Nat := if b then (if a then 2 else 1) else 0

theorem closed (g : Gate x A a b) : GuardReed.onset (run x 13) (A-7) (turn a b) := by
  cases b
  · exact ⟨(literal g.head).mpr g.read,fun i l =>
      by change i<0 at l;omega⟩
  have h : ¬GuardReed.test (run x 13) (A-7) 0 := by
    change ¬fires (run x 13) (A-7)
    rw [literal g.head,g.read];decide
  cases a
  · refine ⟨(literal (secondHead g).1).mpr (secondHead g).2,?_⟩
    intro i l
    change i<1 at l
    rw [show i=0 by omega]
    exact h
  have v : ¬GuardReed.test (run x 13) (A-7) 1 := by
    change ¬fires (run (run x 13) 11) (A-7)
    rw [literal (secondHead g).1,(secondHead g).2];decide
  refine ⟨?_,?_⟩
  · change fires (run (run x 13) (11+11)) (A-7)
    rw [run_add (run x 13),literal (cancelHead g).1,(cancelHead g).2]
  intro i l
  change i<2 at l
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact h
  exact v

end Stop

end Rule30.Copper.GuardReel
