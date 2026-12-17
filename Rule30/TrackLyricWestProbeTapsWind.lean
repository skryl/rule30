import Rule30.TrackLyricWestProbeTapsVisit

/-! The first sweep converts the age bits, marks the first
eligible position and records a bounded instruction slot. The
head bit follows from the next three converted bits. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Stretch (exponent dyadic)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1550

structure Wind (p : CTS.Program) where
  point : Pointer p
  q : Fin 3
  known : Bool

structure Token (p : CTS.Program) where
  bit : Bool
  mark : Bool
  instruction : Fin p.size

variable {p : CTS.Program} {s m i k h : Nat}

def issue (x : Wind p) (z : Bool) : Wind p × Token p :=
  let r := decode x.q z
  let b := candidate x.point && r.1
  (⟨inc x.point,r.2,x.known || b⟩,⟨r.1,b && !x.known,phaseAt x.point⟩)
def begin (p : CTS.Program) : Wind p := ⟨indexAt p 0,0,false⟩
def wind (p : CTS.Program) (s : Nat) : Nat → Wind p
  | 0 => begin p
  | i+1 => (issue (wind p s i) (input s i)).1
def token (p : CTS.Program) (s i : Nat) :=
  (issue (wind p s i) (input s i)).2

theorem windAt (p : CTS.Program) (s i : Nat) :
    wind p s i=⟨indexAt p i,register s i,seen p s i⟩ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [wind,ih,issue,pointer];rfl

theorem tokenAt (p : CTS.Program) (s i : Nat) :
    token p s i=⟨field s i,first p s i,phaseAt (indexAt p i)⟩ := by
  rw [token,windAt];rfl

def symbol (a b c : Bool) := b && (a != c)
theorem truth (h : Nat) (e : h%2=1) :
    symbol (h.testBit 1) (h.testBit 2) (h.testBit 3)=decide (h%16=7 ∨ h%16=13) := by
  apply Bool.eq_iff_iff.mpr
  rw [symbol,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]
  simp only [Nat.testBit_to_div_mod,show 2^1=(2:Nat) by rfl,
    show 2^2=(4:Nat) by rfl,show 2^3=(8:Nat) by rfl,decide_eq_true_eq,
    Ne,decide_eq_decide]
  omega

variable (y : Visit p s m)

theorem headWindow (a : 0<i) (b : i≤3) :
    field s (y.head+i)=(y.h/8^y.k).testBit i := by
  have q := spacing y
  rw [digit y.age y.late y.form (dyadic p).2 (by unfold Visit.head;omega) (by omega),
    show y.head+i-exponent p=i+3*y.k by unfold Visit.head;omega,
    Nat.testBit_add,Nat.pow_mul]

theorem headOdd : (y.h/8^y.k)%2=1 := by
  have z := (oddBit y.rank (Nat.le_refl _) y.pos).mpr rfl
  rw [Nat.testBit_to_div_mod,decide_eq_true_eq,Nat.pow_mul] at z
  exact z

theorem constant : (y.h-1)/8^y.k=y.h/8^y.k := by
  have k := y.pos
  have q : y.h-1=Queue.body y.w+scale y.k y.v := by have := y.rank;omega
  have z : (y.h-1)%2=0 := by
    cases h : y.k with
    | zero => omega
    | succ j => rw [h] at q;exact (Probe.strip _ _ _ _ q).1
  have a : y.h-1+1=y.h := by have := y.rank;omega
  have b : ¬8^y.k ∣ y.h-1+1 := by
    intro r
    have d : 2 ∣ 8^y.k := by
      cases h : y.k with
      | zero => omega
      | succ j => rw [Nat.pow_succ'];exact ⟨4*8^j,by omega⟩
    have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans d r)
    omega
  have := Nat.succ_div_of_not_dvd b
  rw [a] at this
  exact this.symm

theorem headBit :
    symbol (field s (y.head+1)) (field s (y.head+2)) (field s (y.head+3))=y.a := by
  rw [headWindow y (by decide) (by decide),headWindow y (by decide) (by decide),
    headWindow y (by decide) (by decide),truth _ (headOdd y)]
  have u := y.live
  rw [Probe.read,Probe.digit,decoded y.rank,constant y] at u
  split at u
  · contradiction
  exact Option.some.inj u

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
