import Rule30.CopperDeskClock
import Rule30.BobbinLaceWrite

/-! A fixed geometry compares two independent two-bit strings. No address calculation or adjustment of the layout uses the input values. -/
namespace Rule30.Copper.Desk
open Rotor.Front.Pair.Compass hiding bit base clock after
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

variable {x : Row} {k : Nat} {a b c d e : Bool}

def datum (a b c d : Bool) (j : Int) :=
  if j=5 then a else if j=8 ∨ j=9 then b else
  if j=12 ∨ j=14 then c else if j=11 ∨ j=15 then d else false

private theorem separate : ∀a b c d : Bool,∀j : Fin 16,
    (mask a b c d).testBit j.val=((mask false false false false).testBit j.val ^^
      datum a b c d (↑j.val)) := by decide +kernel

private theorem bounded : ∀a b c d : Bool, mask a b c d<2^16 := by decide

/-- Every site sees at most one literal input bit, in fixed polarity. -/
theorem literal (k : Nat) (a b c d : Bool) (z : Int) :
    row k a b c d z=(row k false false false false z ^^ datum a b c d (z-(base k+6))) := by
  unfold row
  dsimp only
  let j := z-(base k+6)
  by_cases v : 0≤j
  · rw [decide_eq_true v,Bool.true_and,Bool.true_and,Bool.xor_assoc]
    by_cases l : j.toNat<16
    · have p := separate a b c d ⟨j.toNat,l⟩
      dsimp only at p
      rw [Int.toNat_of_nonneg v] at p
      rw [p]
    have small (u w r t : Bool) := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (bounded u w r t) (Nat.pow_le_pow_right (by decide) (show 16≤j.toNat by omega)))
    have p : datum a b c d j=false := by
      unfold datum
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rw [small,small,p];simp
  have p : datum a b c d j=false := by
      unfold datum
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rw [decide_eq_false v,Bool.false_and,Bool.false_and,p];simp

theorem Pad.exact (h : Pad x k a b c d) (l : 0<k) (e : Bool) :
    (∃t,double (column x k e) t) ↔ output a b c d e=true := by
  constructor
  · rintro ⟨t,p⟩
    cases g : output a b c d e
    · exact False.elim ((h.off l g).absent t p)
    rfl
  intro g
  exact ⟨_,(h.on l g).first.1⟩

theorem source (a b c d : Bool) :
    Depth.stops (Lace.start [(a,b),(c,d)]) ↔ output a b c d false=true := by
  rw [Depth.stops,Lace.equality,Lace.same]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem Pad.correct (h : Pad x k a b c d) (l : 0<k) :
    (Depth.stops (Lace.start [(a,b),(c,d)]) ↔ Loom.fires x) ∧
    (Depth.stops (Lace.start [(a,b),(c,d)]) →
      Hit (trace x 2) (deadline k+11*c.toNat)) ∧
    (¬Depth.stops (Lace.start [(a,b),(c,d)]) → Quiet (trace x 2)) := by
  rw [source]
  have p := h.exact l false
  rw [direct] at p
  refine ⟨p.symm,?_,?_⟩
  · intro g
    have z := h.on l g
    have s : offset a c d false=11*c.toNat := by
      cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction
    rw [direct,s] at z
    exact z
  intro g
  have v := h.off l (Bool.eq_false_iff.mpr g)
  rw [direct] at v
  exact v

/-- Diagnostic intervention only. The first pair can veto the second wire in either polarity. -/
theorem Pad.veto (h : Pad x k a b c d) (l : 0<k) (g : a≠b) (e : Bool) :
    Cut.Locked (slide (run (change x k e) 6) (base k+4)) 8 ∧ Quiet (column x k e) :=
  ⟨h.firstReject g e,h.off l (by simp [output,g])⟩

/-- If the first pair matches, an intervention on the other raw mismatch bit reverses
the answer for 01, 10, 11. An edit for 00 leaves the answer unchanged. -/
theorem Pad.wire (h : Pad x k a b c d) (l : 0<k) (g : a=b) :
    (∃t,double (column x k true) t) ↔
      ((Loom.fires x ∧ (c || d)=false) ∨ (¬Loom.fires x ∧ (c || d)=true)) := by
  rw [h.exact l,←(h.correct l).1,source,g]
  cases b <;> cases c <;> cases d <;> decide

end Rule30.Copper.Desk
