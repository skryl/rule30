import Rule30.TrackLyricWestBound
import Rule30.TrackLyricWestGeneral

/-! A cubic-time calendar in the actual Queue launch strobe q.
Only the first nonzero pair needs preserving. Its entire prefix has
period dividing 8^(k+1), much shorter than the generic bound obtained
by observing an arbitrary column. -/
namespace Rule30.TrackLyric.West.Rapid
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Slots (lag exponent)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1000

def level (q : Nat) := (q+1).log2
def stride (n : Nat) := 64*2^(n+1)
def pitch (q : Nat) := stride (level q)
def unit (p : CTS.Program) := 131072*period p
def strobe (p : CTS.Program) (q i d : Nat) := pitch q*exponent p q i d+lag q d
def date (p : CTS.Program) (q i d : Nat) := period p*strobe p q i d

variable {p : CTS.Program} {w v : Word} {q i j k d r u : Nat}

theorem large (q : Nat) : 64*(q+1)<pitch q := Nat.mul_lt_mul_of_pos_left
    Nat.lt_log2_self (by decide)

theorem fit (q d : Nat) : lag q d<pitch q := by
  have := Slots.evenDigit q
  have := large q
  unfold lag
  split <;> omega

theorem wide (p : CTS.Program) (q : Nat) : Slots.span p q=period p*pitch q := by
  rw [Slots.span,Slots.block,pitch,stride,level,Nat.mul_comm 64 (period p),Nat.mul_assoc]

theorem size (p : CTS.Program) (q : Nat) :
    pitch q*(8*(Slots.span p q*2^level q))=unit p*2^(3*level q) := by
  rw [wide,pitch,stride,Nat.pow_succ,unit,show (131072:Nat)=64*(64*(8*(2*2))) by decide,
    show 3*level q=level q+(level q+level q) by omega,Nat.pow_add,Nat.pow_add _ (level q)]
  ac_rfl

theorem sharp (p : CTS.Program) (q i d : Nat) :
    strobe p q i d<pitch q*(exponent p q i d+1) := by
  rw [strobe,Nat.mul_succ]
  exact Nat.add_lt_add_left (fit ..) _

theorem low (p : CTS.Program) (q i d : Nat) :
    unit p*2^(3*level q)≤strobe p q i d := by
  rw [←size,strobe]
  apply Nat.le_trans _ (Nat.le_add_right ..)
  apply Nat.mul_le_mul_left
  have z : 2^level q≤q+1 := (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
  have := Nat.mul_le_mul_left (Slots.span p q) z
  rw [exponent,Slots.slot,Slots.base]
  omega

theorem high (l : i<Slots.span p q) (s : d<8) :
    strobe p q i d<unit p*2^(3*level q+1) := by
  have z : q+2≤2^level q*2 := by
    have a : q+1<2^(level q+1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at a
    omega
  rw [Nat.pow_succ,←Nat.mul_assoc,←size,Nat.mul_assoc (pitch q)]
  apply Nat.lt_of_lt_of_le (sharp ..)
  apply Nat.mul_le_mul_left
  have a := Nat.mul_le_mul_left (Slots.span p q) z
  rw [←Nat.mul_assoc (Slots.span p q) (2^level q),Nat.mul_add] at a
  rw [exponent,Slots.slot,Slots.base,Nat.mul_succ]
  omega

theorem monotone (a : q≤u) : pitch q≤pitch u := by
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide : 0<2)
  apply Nat.succ_le_succ
  exact (Nat.le_log2 (by omega : u+1≠0)).mpr
    (Nat.le_trans ((Nat.le_log2 (by omega : q+1≠0)).mp (Nat.le_refl _)) (by omega))

theorem follows (a : q≤u) (b : exponent p q i d<exponent p u j r) :
    date p q i d<date p u j r := by
  apply Nat.mul_lt_mul_of_pos_left _ (positive p)
  exact Nat.lt_of_lt_of_le (sharp ..)
    (Nat.le_trans (Nat.mul_le_mul (monotone a) b) (Nat.le_add_right ..))

theorem ordered (l : i<Slots.span p q) (s : d<8) (a : q<u) :
    date p q i d<date p u j r := by
  have := Slots.ordered (j:=j) l a
  apply follows (Nat.le_of_lt a)
  unfold exponent
  omega

theorem column (s : d<8) (a : i<j) : date p q i d<date p q j r := by
  apply follows (Nat.le_refl q)
  unfold exponent Slots.slot
  omega

theorem stage (s : d<r) : date p q i d<date p q i r := by
  apply follows (Nat.le_refl q)
  unfold exponent
  omega

end Rule30.TrackLyric.West.Rapid
