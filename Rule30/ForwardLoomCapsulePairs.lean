import Rule30.ForwardLoomCapsuleParse

/-! A stronger intervention replaces exactly the complete moving
comparison band at address three. It can then carry any of the four
full two-bit tapes. Only 11 transmits. -/
namespace Rule30.ForwardLoom.Capsule
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)
open Tower.Sentry.Canal (lay)
open Watched.Control.Motion.Vault.Ray (walk)
open Fast (Clock precision)
open Beacon (Stable)

def pair (a b : Bool) :=
  if a then (if b then code else 0x12cfe4393b)
  else (if b then 0x12ccd9913b else 0x12cccfd13b)
def pairRow (n : Nat) (a b : Bool) := lay (pin n) 4 (pair a b)

def readAge (a b : Bool) :=
  if a then (if b then 433 else 305) else (if b then 417 else 289)

variable (n : Nat) (a b : Bool)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem tap12 : (reader n true).tap 12=base n+10 := by
  apply (reader n true).locate ((upper n true).higher 10)
  rw [show (reader n true).P=2 from rfl]
  decide +kernel

set_option maxRecDepth 16000 in
theorem selected :
    pair a b>>>11=walk 0x11f5701b74 (2*readAge a b)>>>11 := by
  cases a <;> cases b <;> decide +kernel

theorem sameBand (i : Int) (l : (reader n true).tap 12<i) :
    moving (pairRow n a b) i=(reader n true).row (readAge a b) i := by
  rw [tap12] at l
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=base n+↑(11+k:Nat) :=
    ⟨(i-base n-11).toNat,by omega⟩
  have e := congrArg (fun z : Nat => z.testBit k) (selected a b)
  simp only [Nat.testBit_shiftRight] at e
  rw [moving,pairRow,show base n+↑(11+k:Nat)+↑(866:Nat)=pin n+1+↑(11+k:Nat) by
    unfold base pin;omega,Tower.Sentry.Canal.upper,e]
  exact ((upper n true).run (2*readAge a b) (11+k)).symm

theorem parses : (reader n true).parse (moving (pairRow n a b)) 3 [a,b]=true := by
  have u : (reader n true).E+readAge a b=launch 3 [a,b] := by cases a <;> cases b <;> rfl
  have q := ((reader n true).parsed u _ _).mpr ⟨rfl,rfl⟩
  rw [Clock.parse,Clock.check,Clock.band] at q ⊢
  intro i l h
  rw [sameBand n a b i l]
  exact q _ l h

theorem exterior (j : Int)
    (l : j≤(reader n true).tap 12+866 ∨ (reader n true).d+866<j) :
    pairRow n a b j=run (board n true) 866 j := by
  rw [landed,pairRow,medium,lay,lay]
  split
  · rfl
  rw [tap12] at l
  change j≤base n+10+866 ∨ base n+34+866<j at l
  unfold base at l
  by_cases g : j≤pin n+11
  · have e : pair a b%2^11=code%2^11 := by cases a <;> cases b <;> decide
    have q := congrArg (fun z : Nat => z.testBit (j-pin n-1).toNat) e
    simpa only [Nat.testBit_mod_two_pow,
      decide_eq_true (by omega : (j-pin n-1).toNat<11),Bool.true_and] using q
  have e : pair a b>>>34=code>>>34 := by cases a <;> cases b <;> decide
  have h : 34≤(j-pin n-1).toNat := by unfold pin at *;omega
  have q := congrArg (fun z : Nat => z.testBit ((j-pin n-1).toNat-34)) e
  simpa only [Nat.testBit_shiftRight,Nat.add_sub_of_le h] using q

end Rule30.ForwardLoom.Capsule
