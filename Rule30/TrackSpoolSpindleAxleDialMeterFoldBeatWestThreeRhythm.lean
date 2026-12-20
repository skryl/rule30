import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestThreeFeed

/-!
The preamble establishes the recurring boundary on rays 13 and 14.
Known prefixes can then grow past the end of the commanded register.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
open Carrier (ray)
open Packet (Has)
set_option maxRecDepth 6400
set_option maxHeartbeats 3400000

def Rhythm (x : Row) (t : Nat) := ∀k,Has (ray x (t+k)) 13 2 (wireBit (k%3))

def scan (p : Block) : Nat → Block
  | 0 => p
  | k+1 => raised (k%3) (scan p k)

theorem header : ∀b u q, covers (endWord b u q) (14,0x5a9) := by decide +kernel

variable {x : Row} {t k : Nat} {b u q : Bool} {p : Block}

theorem Input.supply (h : Input (ray x t) b u q) :
    Carrier.Agree 14 (ray x (t+114)) wall ∧
      Known (ray x (t+114)) (fringe (endWord b u q)) := by
  have a := h.ready
  rw [←Carrier.add] at a
  refine ⟨?_,?_⟩
  · intro j l
    by_cases z : j≤0
    · exact a.prior j z
    obtain ⟨m,d⟩ := header b u q
    have g : ∀i:Fin 14,(0x5a9:Nat).testBit i.val=wall (1+↑i.val) := by decide +kernel
    have e := g ⟨(j-1).toNat,by omega⟩
    dsimp only at d m e
    rw [←d,Nat.testBit_mod_two_pow,decide_eq_true (show (j-1).toNat<14 by omega),
      Bool.true_and,a.value _ (by omega),show (1:Int)+↑(j-1).toNat=j by omega] at e
    exact e
  intro i l
  dsimp only [fringe] at l ⊢
  rw [Nat.testBit_shiftRight,a.value _ (by omega),show (1:Int)+↑(14+i:Nat)=15+↑i by omega]

theorem Input.clock (h : Input (ray x t) b u q) : Rhythm x (t+114) := by
  have a : ∀n:Fin 3,∀i:Fin 2,(wireBit n.val).testBit i.val=
      wall (13+↑i.val+12*↑n.val) := by decide +kernel
  intro k i l
  rw [Carrier.add,h.supply.1.after k _ (by omega),move]
  exact (a ⟨k%3,by omega⟩ ⟨i,l⟩).trans (period _ _ (by dsimp only;omega))

theorem Rhythm.run (h : Rhythm x t) (v : Known (ray x t) p) (k : Nat) :
    Known (ray x (t+k)) (scan p k) := by
  induction k with
  | zero => exact v
  | succ k ih =>
    rw [←Nat.add_assoc,scan]
    exact rise (h k) ih

theorem Rhythm.later (h : Rhythm x t) (a : 3∣k) : Rhythm x (t+k) := by
  intro j
  have e := h (k+j)
  rwa [←Nat.add_assoc,show (k+j)%3=j%3 by omega] at e

theorem Rhythm.edit {i : Int} (h : Rhythm x t) (l : 14<i) (v : Bool) :
    Rhythm (alter x t i v) 0 := by
  have e : Carrier.Agree 14 (ray (alter x t i v) 0) (ray x t) :=
    fun j a=>(sites x t i v).2 j (by omega)
  intro j r u
  rw [Carrier.add,e.after j _ (by omega),←Carrier.add]
  exact h j r u

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
