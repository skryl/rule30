import Rule30.WatchHeadBeaconFetch

/-!
A candidate number of ordinary ticks bounds the entire test.
At a nonempty launch exactly one candidate works. Its digits
require only the current width and a bounded sample of the
program rails and selector. The correct candidate always exceeds
the two ticks used by the selector.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (someUpTo anyBound)
open HeadRom (Deck span count)
open HeadEmitter (Catalog deck)
open Plan.Packed (pack pack_bit)
open Ruler (frame)

def duration (x : Row) (B m : Nat) := pack (transmit x B) (paste (ruler x B)+m)

def eventAt (x : Row) (B t : Nat) :=
  !x 12 && someUpTo t fun m =>
    HeadRom.endAt (readout x B) m && decide (t=duration x B m)

theorem rangeBound {o r : Nat} (a : o<r) (b : Bool) (w v : Word) :
    let p := paste (fields o r (b::w))
    2^p*count w v+2^r*(31-HeadRom.digit b w.head?)<2^(p+span v) := by
  let p := paste (fields o r (b::w))
  have h : r+5≤p := by unfold p;rw [offset a];omega
  have l := lowRoom r (31-HeadRom.digit b w.head?) p h (by omega)
  have e : count w v<2^span v := by
    rw [HeadRom.count]
    split
    · exact (HeadRom.capacity v 1 (by decide) (by decide)).2
    exact (HeadRom.capacity v 2 (by decide) (by decide)).2
  have g := Nat.mul_le_mul_left (2^p) (Nat.succ_le_of_lt e)
  rw [Nat.mul_succ,←Nat.pow_add] at g
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left l _) g

theorem exactTime (z : Word) (p : Catalog) (j : Nat) (b : Bool) (w : Word) (a : 0<z.length)
    {B : Nat} (h : Span.covers (state z p j (b::w)) B) :
    let x := state z p j (b::w)
    let v := output z p j (b::w)
    duration x B (span v)=wait z j b w v := by
  dsimp only
  apply Nat.eq_of_testBit_eq
  intro i
  rw [duration,pack_bit]
  by_cases l : i<paste (ruler (state z p j (b::w)) B)+span (output z p j (b::w))
  · rw [decide_eq_true l,Bool.true_and]
    exact emitted z p j b w a h i l
  rw [decide_eq_false l,Bool.false_and]
  symm
  apply Nat.testBit_lt_two_pow
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt l))
  rw [parts,intervalStart z j b w,state,shape _ _ _ _ h]
  exact rangeBound (padding z j) b w _

theorem enough (z : Word) (j : Nat) (b : Bool) (w v : Word) :
    32≤wait z j b w v ∧ span v≤wait z j b w v := by
  have g : 32≤period z := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have e := (HeadRom.popRank j b w).1
  have a := HeadRom.sizeBound (j+1) w v
  rw [wait]
  exact ⟨Nat.le_trans g (Nat.le_mul_of_pos_right _ (by omega)),
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))⟩

theorem progress (z : Word) (p : Catalog) (j : Nat) (w : Word)
    {B t : Nat} (e : eventAt (state z p j w) B t=true) : w≠[] := by
  rw [eventAt,Bool.and_eq_true] at e
  have h := e.1
  rw [state,empty,Bool.not_eq_true'] at h
  simpa using h

theorem unique (z : Word) (p : Catalog) (j : Nat) (b : Bool) (w : Word) (a : 0<z.length)
    {B : Nat} (h : Span.covers (state z p j (b::w)) B) (t : Nat) :
    eventAt (state z p j (b::w)) B t=true ↔ t=wait z j b w (output z p j (b::w)) := by
  have e : state z p j (b::w) 12=false := empty ..
  have f := endLine z p j (b::w) a h
  have g := exactTime z p j b w a h
  dsimp only at g
  simp only [eventAt,e,Bool.not_false,Bool.true_and,anyBound,HeadRom.checkedEnd,
    Bool.and_eq_true,decide_eq_true_iff]
  constructor
  · rintro ⟨m,_,r,s⟩
    rw [s,HeadRom.lengthUnique r f,g]
  rintro rfl
  exact ⟨_,(enough ..).2,f,g.symm⟩

theorem transition (z : Word) (p : Catalog) (j : Nat) (b : Bool) (w : Word) :
    let v := output z p j (b::w)
    frame (state z p j (b::w)) (wait z j b w v)=state z p (j+1) (w++v) := by
  dsimp only [state,row,wait]
  rw [time,←Nat.add_assoc,(HeadRom.popRank ..).2.2,HeadRom.appended]

end Rule30.HeadBeacon
