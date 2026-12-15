import Rule30.WatchHeadRelayDelay

/-!
The launch width and physical fields suffice for the main delay.
Reuse the nine-place lookahead stream on the cleared width. The
payload and phase are never supplied to this operation.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Plan (Target)
open HeadRom (span count)
open HeadBeacon (channelBit timingBit paste)
open HeadBeacon.Stream (scan columns binary toNat)

def main (m : Nat) (x : Row) (B k : Nat) :=
  toNat (scan (columns (readout m x) k) (binary (clear m (ruler m x B))))

theorem countBit (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) (i : Nat)
    (a : i<span (emit p j b)) :
    channelBit (base p u j (b::w)) (readout (length p) (row p u j (b::w))) i=
      (count w (emit p j b)).testBit i := by
  let c := if w.isEmpty then 1 else 2
  have lo : 1≤c := by unfold c;split <;> decide
  have hi : c≤2 := by unfold c;split <;> decide
  have e := field p u j b w c lo hi
  have g := congrArg (fun n : Nat => n.testBit i) e
  dsimp only at g
  rw [HeadRom.field,Plan.Packed.pack_bit,decide_eq_true a,Bool.true_and] at g
  rw [channelBit,base,HeadBeacon.emptyAfter (padding p u j)]
  refine g.trans ?_
  cases w <;> rfl

theorem transfer (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) (i : Nat)
    (l : i<paste (base p u j (b::w))+span (emit p j b)) :
    let n := base p u j (b::w)
    let y := readout (length p) (row p u j (b::w))
    timingBit n (channelBit n y) i=(wait p u j b w).testBit i := by
  rw [timing]
  dsimp only [timingBit]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  exact countBit p u j b w (i-paste (base p u j (b::w))) (by omega)

theorem received (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) (k : Nat)
    {B : Nat} (h : Span.covers (row p u j (b::w)) B) :
    let x := row p u j (b::w)
    let n := base p u j (b::w)
    let y := readout (length p) x
    main (length p) x B k=Plan.Packed.pack (timingBit n (channelBit n y)) (paste n+k) := by
  dsimp only
  rw [main,normalized _ _ _ _ h,base,HeadBeacon.Stream.fromWidth (padding p u j),
    ←HeadBeacon.Stream.fromTime (padding p u j),HeadBeacon.Stream.decode]

theorem copied (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word)
    {B : Nat} (h : Span.covers (row p u j (b::w)) B) :
    main (length p) (row p u j (b::w)) B (span (emit p j b))=wait p u j b w := by
  rw [received _ _ _ _ _ _ h]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Plan.Packed.pack_bit]
  by_cases l : i<paste (base p u j (b::w))+span (emit p j b)
  · rw [decide_eq_true l,Bool.true_and]
    exact transfer p u j b w i l
  rw [decide_eq_false l,Bool.false_and]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (fits ..)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt l)))).symm

end Rule30.HeadRelay
