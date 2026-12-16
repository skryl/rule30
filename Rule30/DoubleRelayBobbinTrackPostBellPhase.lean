import Rule30.DoubleRelayBobbinTrackPostResult

/-! A whole number of extra tap periods can align a landing with
one fixed congruence class of the five-command register clock. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell
open HiddenTile.Ivy.Fifo (Word)
open TrackUniform (gate pack)
set_option Elab.async false

def exponent (P w : Word) := (pack w).length+1+(192*P.length+284)
def inv (r : Nat) := 16866*10648^r
def adjust (r z : Nat) := (inv r*(21295-z%21295))%21295

theorem power (P w : Word) : (gate P w).P=2^exponent P w := by
  rw [TrackUniform.period,TrackTriplet.ticks,exponent,←Nat.pow_add]

theorem back (r : Nat) : (64361*2^r*inv r)%21295=1 := by
  have h : (2*10648)^r%21295=1 := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Nat.pow_succ,Nat.mul_mod,ih]
  rw [inv,show 64361*2^r*(16866*10648^r)=64361*16866*(2*10648)^r by
    rw [Nat.mul_pow];ac_rfl,Nat.mul_mod,h]

theorem zero (r z : Nat) : (z+64361*2^r*adjust r z)%21295=0 := by
  rw [adjust,Nat.add_mod,Nat.mul_mod_mod,←Nat.mul_assoc,Nat.mul_mod,back,Nat.one_mul,
    Nat.mod_mod,←Nat.add_mod]
  omega

theorem aligned (r a : Nat) (l : 4∣a) :
    (a+64361*(4*2^r*adjust r (a/4))+482)%85180=482 := by
  have e := zero r (a/4)
  rw [show 64361*(4*2^r*adjust r (a/4))=4*(64361*2^r*adjust r (a/4)) by ac_rfl]
  omega

def turns (P w : Word) (i t k : Nat) :=
  adjust (exponent P w+3*i) ((t+64360*k)/4)

def wait (P w : Word) (i t k : Nat) :=
  (gate P w).P*(2^(3*i+2)*turns P w i t k)

theorem waitBound (P w : Word) (i t k : Nat) :
    wait P w i t k≤(gate P w).P*(2^(3*i+2)*21295) := by
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact Nat.le_of_lt (Nat.mod_lt _ (by decide))

theorem phase (P w : Word) (i t k : Nat) (l : 4∣t) :
    (t+wait P w i t k+64360*(k+wait P w i t k)+482)%85180=482 := by
  have q : wait P w i t k=
      4*2^(exponent P w+3*i)*adjust (exponent P w+3*i) ((t+64360*k)/4) := by
    rw [wait,turns,power,Nat.pow_add _ _ 2,Nat.pow_add _ (exponent P w),show 2^2=4 from rfl]
    rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm 4]
  have z := aligned (exponent P w+3*i) (t+64360*k) (by omega)
  rw [←q] at z
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Bell
