import Rule30.TrackLyricWestRapid

/-! The absolute path needs only the raw tick and the fixed period P.
The current strobe, active column and subphase are also recoverable
from the tick at every scheduled observation. -/
namespace Rule30.TrackLyric.West.Rapid
open Rotor.Front.Pair.Compass
open Slots (exponent)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1200

def zone (p : CTS.Program) (t : Nat) := ((t/period p)/unit p).log2/3
def serial (p : CTS.Program) (t : Nat) := t/period p/stride (zone p t)
def cells (p : CTS.Program) (t : Nat) := period p*stride (zone p t)
def label (p : CTS.Program) (t : Nat) := serial p t/8/cells p t-1
def place (p : CTS.Program) (t : Nat) := serial p t/8%cells p t
def path (p : CTS.Program) (t : Nat) : Int := t-3-↑(place p t)
def signal (p : CTS.Program) (x : Row) (t : Nat) := run x t (path p t)

variable {p : CTS.Program} {q i d : Nat}

theorem recover (l : i<Slots.span p q) (s : d<8) :
    zone p (date p q i d)=level q := by
  have y : 0<unit p := Nat.mul_pos (by decide) (positive _)
  have b : 2^(3*level q)≤strobe p q i d/unit p :=
    (Nat.le_div_iff_mul_le y).mpr (by rw [Nat.mul_comm];exact low ..)
  have c : strobe p q i d/unit p<2^(3*level q+1) :=
    (Nat.div_lt_iff_lt_mul y).mpr (by rw [Nat.mul_comm];exact high l s)
  have nz : strobe p q i d/unit p≠0 :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) b)
  have := (Nat.le_log2 nz).mpr b
  have := (Nat.log2_lt nz).mpr c
  rw [zone,date,Nat.mul_div_cancel_left _ (positive p)]
  omega

theorem serialAt (l : i<Slots.span p q) (s : d<8) :
    serial p (date p q i d)=exponent p q i d := by
  rw [serial,recover l s,date,Nat.mul_div_cancel_left _ (positive p),strobe,←pitch,
    Nat.add_comm,Nat.add_mul_div_left _ _ (Nat.lt_trans (by omega) (large q)),
    Nat.div_eq_of_lt (fit ..),Nat.zero_add]

theorem cellsAt (l : i<Slots.span p q) (s : d<8) :
    cells p (date p q i d)=Slots.span p q := by rw [cells,recover l s,wide];rfl

theorem decode (l : i<Slots.span p q) (s : d<8) :
    label p (date p q i d)=q ∧ place p (date p q i d)=i ∧ serial p (date p q i d)%8=d := by
  have e : exponent p q i d/8=Slots.slot p q i := by unfold exponent;omega
  rw [label,place,cellsAt l s,serialAt l s,e,Slots.slot,Slots.base,
    Nat.add_comm _ i,Nat.add_mul_div_left _ _ (Slots.wide ..),Nat.div_eq_of_lt l,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  unfold exponent
  omega

theorem cubic (l : i<Slots.span p q) (s : d<8) :
    date p q i d<262144*period p*period p*(q+1)^3 := by
  have a : 2^level q≤q+1 := (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
  have h := high l s
  rw [unit,Nat.pow_succ,Nat.mul_comm 3 (level q),Nat.pow_mul] at h
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (positive p))
  rw [show (262144:Nat)=131072*2 by decide,show
    period p*(131072*period p*((2^level q)^3*2))=131072*2*period p*period p*(2^level q)^3
    by ac_rfl]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _)

theorem small (p : CTS.Program) (q i d : Nat) : (q+1)^3≤date p q i d := by
  have a : q+1≤2^(level q+1) := Nat.le_of_lt Nat.lt_log2_self
  have y : 8≤unit p := by have := positive p;unfold unit;omega
  have b : (q+1)^3≤unit p*2^(3*level q) := by
    apply Nat.le_trans (Nat.pow_le_pow_left a _)
    rw [←Nat.pow_mul,show (level q+1)*3=3+3*level q by omega,Nat.pow_add]
    exact Nat.mul_le_mul_right _ y
  exact Nat.le_trans b (Nat.le_trans (low p q i d) (Nat.le_mul_of_pos_left _ (positive p)))

end Rule30.TrackLyric.West.Rapid
