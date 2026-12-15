import Rule30.WatchHeadRelayAdjust

/-!
The number of control positions m fixes the wiring and a finite
calendar. With this sole parameter, the observed row, a bound on
its left support and a proposed duration suffice for a substep
test. No table entries, program phase or input are supplied.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass
open Queue (someUpTo anyBound)
open Pulse (Word)
open Plan (Target)
open HeadRom (span)
open HeadBeacon (paste secondOne)

def command (m : Nat) (x : Row) (B k : Nat) :=
  let N := ruler m x B
  let n := clear m N
  Plan.Packed.pack
    (adjust (HeadBeacon.order (capacity m)) (secondOne n) (N%header m)
      (laterOffset m N) (main m x B k).testBit)
    (paste n+k)

def eventAt (m : Nat) (x : Row) (B t : Nat) :=
  !x 12 && someUpTo t fun k =>
    HeadRom.endAt (readout m x) k && decide (t=command m x B k)

theorem issued (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word)
    {B : Nat} (h : Span.covers (row p u j (b::w)) B) :
    command (length p) (row p u j (b::w)) B (span (emit p j b))=elapsed p u j b w := by
  have e : secondOne (base p u j (b::w))=origin p u j := HeadBeacon.second (padding p u j) _
  have a : origin p u j<paste (base p u j (b::w)) := by
    rw [base,HeadBeacon.offset (padding p u j)];omega
  dsimp only [command]
  rw [normalized _ _ _ _ h,residueAt _ _ _ _ h,successor _ _ _ _ h,
    copied _ _ _ _ _ h,e]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Plan.Packed.pack_bit,adjusted]
  by_cases l : i<paste (base p u j (b::w))+span (emit p j b)
  · rw [decide_eq_true l,Bool.true_and]
  have z := granularity p u
  have y := padding p u j
  rw [decide_eq_false l,Bool.false_and,adjust,if_neg (by omega),if_neg (by omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (fits ..)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt l)))).symm

theorem unique (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word)
    {B : Nat} (h : Span.covers (row p u j (b::w)) B) (t : Nat) :
    eventAt (length p) (row p u j (b::w)) B t=true ↔ t=elapsed p u j b w := by
  have f := endLine p u j b w
  have g := issued p u j b w h
  have z : row p u j (b::w) 12=false := empty ..
  simp only [eventAt,z,Bool.not_false,Bool.true_and,anyBound,HeadRom.checkedEnd,
    Bool.and_eq_true,decide_eq_true_iff]
  constructor
  · rintro ⟨k,_,r,s⟩
    rw [s,HeadRom.lengthUnique r f,g]
  rintro rfl
  exact ⟨_,Nat.le_of_lt (progress ..),f,g.symm⟩

theorem silence (p : Target) (u : Word) (j B t : Nat) :
    eventAt (length p) (row p u j []) B t=false := by
  rw [eventAt,empty];rfl

end Rule30.HeadRelay
