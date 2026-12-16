import Rule30.CopperAltoRead

/-! The actual high-only schedule gives an explicit quiet interval of every finite length. The physical row itself is definable for every input, independently of proofs about it. -/
namespace Rule30.Copper.Alto
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}
open HiddenTile.Holly (Held width data batch)
open HiddenTile.Holly.Home.Nine (place placed)
open Routing.Op (LeftEq)
variable {u v' : Nat → Bool} {m : Meter.Slot} {x y : Row}

open Track.Latch.Bell (exact_date ordered vacant)

theorem expanding (p : CTS.Program) (w : Word) (g : Meter.wide p) (j : Nat) :
    Solo.time p w j+524288*(j+2)≤Solo.time p w (j+1) := by
  have l : 524288≤(Solo.plate p w).P := by
    have q : 0<(Solo.plate p w).P := (Solo.plate p w).e.positive _
    apply Nat.le_of_dvd q
    rw [Solo.period]
    exact Nat.dvd_mul_left_of_dvd (Meter.divides g) _
  have e : Solo.moment w j (Solo.hands p w j)+(j+2)≤
      Solo.moment w (j+1) (Solo.hands p w (j+1)) := by
    rw [Solo.moment,Solo.moment,Solo.hands,ForwardLoom.Spur.Walker.advance,TrackClock.margin]
    dsimp only
    have m := Solo.bounded j
    have := Nat.lt_two_pow_self (n:=3*j)
    omega
  have a := Nat.mul_le_mul_left (Solo.plate p w).P e
  rw [Nat.mul_add] at a
  have b := Nat.mul_le_mul_right (j+2) l
  rw [Solo.time,Solo.time,Solo.tickAt,Solo.tickAt]
  omega

theorem space (h : Emitter P v H) (j : Nat) :
    epoch (Solo.pulses P v) j+j+2≤epoch (Solo.pulses P v) (j+1) := by
  have high := (Solo.read h).1
  have r : j≤Solo.marked P v j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => have a := (high j).2.2.1;omega
  have y := expanding _ (Weave.input v) (Meter.latchWide P) (Solo.marked P v j)
  have a := exact_date (Solo.schedule h) j
  have b := exact_date (Solo.schedule h) (j+1)
  have z := ordered (Solo.supplied P v) (show Solo.marked P v j+1≤Solo.marked P v (j+1) from
    (high j).2.2.1)
  have c := exact_date (Solo.supplied P v) (Solo.marked P v j+1)
  change 524288*epoch (Solo.pulses P v) j=524287+Solo.time (table P) (Weave.input v) (Solo.marked P v j) at a
  change 524288*epoch (Solo.pulses P v) (j+1)=524287+Solo.time (table P) (Weave.input v) (Solo.marked P v (j+1)) at b
  change epoch (Solo.clock P v) (Solo.marked P v j+1)≤epoch (Solo.pulses P v) (j+1) at z
  change 524288*epoch (Solo.clock P v) (Solo.marked P v j+1)=524287+Solo.time (table P) (Weave.input v) (Solo.marked P v j+1) at c
  omega

def wireBits (P v : Word) := pin (Solo.pulses P v)
def skipTo (P v : Word) (d : Nat) := epoch (Solo.pulses P v) d+1

theorem sparse (h : Emitter P v H) : spaced (wireBits P v) (skipTo P v) := by
  intro d k a b
  unfold skipTo at a b
  have := space h d
  exact vacant (Solo.schedule h) (i:=d) (by omega) (by omega)

def supply (h : Emitter P v H) : Supply := ⟨wireBits P v,skipTo P v,sparse h⟩
def assembled (h : Emitter P v H) := carrier _ (Weave.input v) (Meter.latchWide P) (supply h)
def sheet (P v : Word) := board (table P) (Weave.input v) (wireBits P v)

theorem ordinary (h : Emitter P v H) : (assembled h).row=sheet P v := rfl
theorem reads (h : Emitter P v H) : (assembled h).clock.Enabled (table P) :=
  loaded _ (Weave.input v) (Meter.latchWide P) (supply h)

end Rule30.Copper.Alto
