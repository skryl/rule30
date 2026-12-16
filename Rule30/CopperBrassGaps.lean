import Rule30.CopperBrassBound

/-! The high-only dates are at least exponential with base eight. Hence no periodic exterior can maintain the legal stationary control blocks for any complete compiled execution. -/
namespace Rule30.Copper.Brass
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
open HiddenTile.Birch (Exterior)
open Alto hiding step
open Track.Post
variable {u v' : Nat → Bool} {m : Meter.Slot} {x y : Row}

open Track.Latch.Bell (exact_date vacant)

theorem exponential (h : Emitter P v H) (i : Nat) :
    2^(3*i)≤epoch (Solo.pulses P v) i := by
  have l : i≤Solo.marked P v i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have := ((Solo.read h).1 i).2.2.1;omega
  have z : 2^(3*i)≤2^(3*Solo.marked P v i) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  let j := Solo.marked P v i
  let p := table P
  let w := Weave.input v
  have b : 2^(3*j)≤Solo.moment w j (Solo.hands p w j) := by
    rw [Solo.moment,TrackClock.headSkip]
    omega
  have s : 524288≤(Solo.plate p w).P := by
    have q : 0<(Solo.plate p w).P := (Solo.plate p w).e.positive _
    apply Nat.le_of_dvd q
    rw [Solo.period]
    exact Nat.dvd_mul_left_of_dvd (Meter.divides (Meter.latchWide P)) _
  have c := Nat.mul_le_mul s (Nat.le_trans z b)
  have a := exact_date (Solo.schedule h) i
  change 524288*epoch (Solo.pulses P v) i=
    524287+((Solo.plate p w).P*Solo.moment w j (Solo.hands p w j)+1) at a
  omega

theorem stretch (D : Nat → Nat) (g : ∀i,2^(3*i)≤D i) (c : Nat) :
    ∃i,2*D i+c+2≤D (i+1) := by
  apply Classical.byContradiction
  intro a
  have r (i : Nat) : D i+(c+2)≤2^i*(D 0+(c+2)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have b : D (i+1)<2*D i+c+2 := Nat.lt_of_not_ge fun l => a ⟨i,l⟩
      rw [Nat.pow_succ',Nat.mul_assoc]
      omega
  let i := D 0+(c+2)
  have q : i<2^(2*i) := Nat.lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n:=2*i))
  have y := Nat.mul_lt_mul_of_pos_left q (Nat.two_pow_pos i)
  rw [←Nat.pow_add,show i+2*i=3*i by omega] at y
  have l : D i+(c+2)≤2^i*i := r i
  have z := g i
  omega

theorem gaps (h : Emitter P v H) : escapes (wireBits P v) := by
  intro c
  let D := epoch (Solo.pulses P v)
  obtain ⟨m,g⟩ := stretch D (exponential h) c
  let n := D m+1
  let d := D (m+1)-n
  have e : n+d=D (m+1) := by unfold d n;omega
  refine ⟨n,d,by unfold d n;omega,?_,?_⟩
  · intro i l
    apply vacant (Solo.schedule h) (i:=m)
    · change D m<n+i
      unfold n;omega
    change n+i<D (m+1)
    omega
  rw [e]
  exact Track.Latch.Bell.pulse (Solo.schedule h) _

theorem impossible (h : Emitter P v H) (g : traceOK x (wireBits P v)) (a p : Nat)
    (l : 0<p) : ¬Exterior x a p := no_supply g (gaps h) _ l _

theorem aperiodic (h : Emitter P v H) (a p : Nat) (l : 0<p) :
    ¬Exterior (sheet P v) a p := impossible h (presents (western _ _ _)) a p l

end Rule30.Copper.Brass
