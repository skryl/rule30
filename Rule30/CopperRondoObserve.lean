import Rule30.CopperRondoGap

/-! Changing from the sample clock to the launch clock shifts each event by a known endpoint term. Both have a phase-and-gap formula on adjacent high events. -/
namespace Rule30.Copper.Rondo
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial seed table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}

private theorem moved (P v : Word) (j : Nat) :
    trace P v false j%5=(trace P v true j+3*speed j)%5 := by
  change strobes (table P) (Weave.input v) j%5=(starts _ _ _+_)%5
  rw [TrackClock.elapsed,TrackClock.headSkip,Nat.add_mod,Nat.mul_mod,scale,Nat.one_mul,
    speed,Nat.add_mod (starts _ _ j) (3*2^(3*j)),Nat.mod_mod]

private theorem ordered (P v : Word) (b : Bool) (h : i<j) :
    trace P v b i<trace P v b j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (show i≤j by omega) with e|e
    · rw [e];exact Track.Latch.Clock.rising _ _ _ _
    exact Nat.lt_trans (ih e) (Track.Latch.Clock.rising _ _ _ _)

theorem launched (h : Emitter P v H) (a : Adj (initial P v) i j) (z : i%8≠5) :
    (trace P v true j-trace P v true i)%5=
      (4*speed j+4*speed i+digest (i%8))%5 := by
  have u := observed h a z
  have x := moved P v i
  have y := moved P v j
  have f := ordered P v false a.2.2.1
  have g := ordered P v true a.2.2.1
  omega

def shade (launch : Bool) (p d : Nat) :=
  let a := speed p
  let b := speed ((p+d)%8)
  (if launch then 4*b+4*a+digest p else 2*b+a+digest p)%5

theorem five (h : Emitter P v H) (a : Adj (initial P v) i j) (z : i%8≠5) (b : Bool) :
    (trace P v b j-trace P v b i)%5=shade b (i%8) (j-i) := by
  have p := a.2.2.1
  have e := rate i
  have f := rate j
  unfold shade
  rw [show (i%8+(j-i))%8=j%8 by omega]
  cases b
  · rw [observed h a z]
    simp only [Bool.false_eq_true,if_false];omega
  rw [launched h a z]
  simp only [if_true];omega

end Rule30.Copper.Rondo
