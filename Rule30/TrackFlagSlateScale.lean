import Rule30.TrackFlagSlateRead

/-! A binary epoch index carries a raw square of octal digits in
the middle. Its low bits select the packet and bit within that
square. The leading bit determines the side length. -/
namespace Rule30.TrackFlag.Slate
open Rotor.Front.Pair.Compass
open Queue (panel)
open Glide (P pos)
set_option Elab.async false
set_option maxHeartbeats 2400000

def order (e : Nat) := (e.log2/16).log2/2
def side (e : Nat) := 2^order e
def width (e : Nat) := span (side e)
def ticket (e : Nat) := e/width e%radix (side e)^side e
def ask (e : Nat) := ticket e%radix (side e)
def signal (e : Nat) := wire (side e) (ticket e) (e%width e)

def enabled (period e : Nat) := 2*period.log2+16≤e.log2
instance (q e : Nat) : Decidable (enabled q e) := by unfold enabled;infer_instance

theorem positive (e : Nat) : 0<side e := Nat.two_pow_pos _
theorem length (e : Nat) : 0<width e := Nat.mul_pos (by decide) (Nat.mul_pos (positive e) (positive e))
theorem tight (e : Nat) : ticket e<radix (side e)^side e := Nat.mod_lt _ (Nat.pow_pos (room _))
theorem low (e : Nat) : ask e<radix (side e) := Nat.mod_lt _ (room _)
theorem power (n : Nat) : radix n=2^(3*n) := by rw [Nat.pow_mul];rfl

theorem exponent (e : Nat) : width e=2^(4+2*order e) := by
  rw [width,span,side,Nat.pow_add,show 2*order e=order e+order e by omega,Nat.pow_add]

variable {p : CTS.Program} {q e : Nat}

theorem allowance (a : enabled q e) : width e≤e.log2 := by
  have h : e.log2/16≠0 := by unfold enabled at a;omega
  have d : 2*order e≤(e.log2/16).log2 := by unfold order;omega
  have u := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) d) (Nat.log2_self_le h)
  rw [exponent,Nat.pow_add,show 2^4=16 by rfl]
  omega

theorem balance (a : enabled q e) :
    q.log2+3*side e+4≤e.log2 ∧ 4+2*order e+3*(side e*side e)≤e.log2 := by
  have h := allowance a
  have k := Nat.le_mul_of_pos_right (side e) (positive e)
  have d : 4+2*order e<width e := by rw [exponent];exact Nat.lt_two_pow_self
  have v : order e<side e := Nat.lt_two_pow_self
  unfold width span at h d
  unfold enabled at a
  omega

theorem alive (a : enabled q e) : e≠0 := by
  intro f
  rw [f,enabled,Nat.log2_zero] at a
  omega

theorem scale (g : enabled (P p) e) :
    TrackPairRead.size (panel p) (3*side e)<e := by
  have d := (Nat.le_log2 (alive g)).mp (balance g).1
  have a := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n:=P p))
    (Nat.two_pow_pos (3*side e+2))
  have b := Nat.mul_lt_mul_of_pos_left a (by decide : 0<2)
  rw [←Nat.pow_add,←Nat.pow_succ',Nat.succ_eq_add_one,show (P p).log2+1+(3*side e+2)+1=(P p).log2+3*side e+4 by omega] at b
  exact Nat.lt_of_lt_of_le b d

theorem enough (g : enabled q e) : 3*side e+3≤Walk.exponent e := by
  have d := (balance g).1
  have t := Nat.log2_le_self e
  unfold Walk.exponent
  omega

end Rule30.TrackFlag.Slate
