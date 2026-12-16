import Rule30.TrackChimePulseDetect

/-! A second visit of the same physical tap, 35 half-periods later,
presents the complementary command bit. Each visit starts a translated
copy of the western vertical clock up to the first possible crossing. -/
namespace Rule30.TrackChime.Pulse.Pair
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open TrackUniform (gate stepSize)
open DoubleRelay.Bobbin.Track hiding frame
open Cycle (Board)
set_option Elab.async false
set_option maxHeartbeats 1500000

def span (P w : Word) (m i : Nat) := (gate P w).P*2^(3*i+1+12*m)

theorem size (P w : Word) (m i : Nat) : span P w m i=2*(stepSize P w i*scale m) := by
  rw [span,Nat.pow_add 2 (3*i+1),Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc,
    Nat.mul_comm _ 2,Nat.mul_assoc 2]
  rfl

theorem long (P w : Word) (m i : Nat) : 2147483648≤span P w m i :=
  Nat.le_trans (Cycle.large P w) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

def other (t q : Nat) := t+35*q
def finish (t q : Nat) := t+70*q
def station (t : Nat) := (t:Int)-1048576

theorem second (c : Clock) (n j : Nat) :
    Ruler.frame c.x (other (c.P*n) (c.P*2^j)) (c.tap j)=
      (!Ruler.frame c.x (c.P*n) (c.tap j)) ∧
    ∀k>c.tap j,Ruler.frame c.x (other (c.P*n) (c.P*2^j)) k=
      Ruler.frame c.x (c.P*n) k := by
  rw [other,Nat.mul_comm 35,Nat.mul_assoc c.P,←Nat.mul_add]
  change c.row (n+2^j*35) (c.tap j)=(!c.row n (c.tap j)) ∧ _
  rw [Clock.stride,decide_eq_true (by decide),Bool.xor_true]
  exact ⟨rfl,c.periodic n j 35⟩

variable {P w : Word} {H : Prop} (a : Board P w) (m : Nat)

def lag (i : Nat) := (-ray a m i-1048576).toNat
def epoch (i : Nat) := other (tick a m i) (span P w m i)

theorem range (l : wide a m) (e : a.R=73400320) (i : Nat) :
    146800640≤lag a m i ∧ lag a m i<2*span P w m i ∧
    ray a m i+↑(lag a m i)= -1048576 := by
  have z := openRay a m i 0 (by unfold safe;unfold wide at l;omega)
  have y := a.lower (3*i+1+12*m)
  have v := long P w m i
  change -(span P w m i:Int)-2*↑a.R≤ray a m i at y
  unfold lag
  omega

variable (h : Latch.Emitter P w H) (g : Octet.Armed a.x) (l : wide a m)
include h g l

theorem complement (i : Nat) :
    Signal a.x (epoch a m i) (ray a m i) (!TrackTriplet.samples P w i) := by
  have z : Ruler.frame a.x (epoch a m i) (ray a m i)=
      (!Ruler.frame a.x (tick a m i) (ray a m i)) ∧
      ∀k>ray a m i,Ruler.frame a.x (epoch a m i) k=Ruler.frame a.x (tick a m i) k := by
    rw [epoch,date a m h g l,Nat.mul_assoc]
    exact second a.device _ (3*i+1+12*m)
  have s := signal a m h g l i
  constructor
  · rw [z.1,s.1]
    cases a.x (ray a m i) <;> simp
  intro k d
  exact (z.2 k d).trans (s.2 k d)

theorem separated {i j : Nat} (p : i<j) :
    finish (tick a m i) (span P w m i)<tick a m j := by
  have b : Cycle.Board.base P w i*scale m≤Cycle.Board.base P w j*scale m :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.le_of_lt (TrackTriplet.increasing P w p)) _))
  have f : 8*stepSize P w i≤stepSize P w j := by
    rw [stepSize,stepSize,Nat.mul_left_comm 8]
    apply Nat.mul_le_mul_left
    rw [show 8=2^3 from rfl,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have z := Nat.mul_le_mul_right (scale m) f
  rw [Nat.mul_assoc] at z
  have v := long P w m i
  rw [size] at v
  rw [finish,size,interval a m h g l,interval a m h g l]
  omega

end Rule30.TrackChime.Pulse.Pair
