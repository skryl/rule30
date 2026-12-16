import Rule30.TrackChimeShortSense

/-! Only twelve extra dyadic levels provide a five-sample clock
prefix at every visit. The returning second visit is complementary. -/
namespace Rule30.TrackChime.Short
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word)
open Fast (Clock)
open TrackUniform (gate retry)
open DoubleRelay.Bobbin.Track hiding frame
open ForwardLoom.Spur
open Pulse (Signal scale due)
open Pulse.Pair (other wins Prompt)
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {P w : Word} {H : Prop}

def slot (i : Nat) := 3*i+1+12*1
def ray (P w : Word) (i : Nat) := (clock P w).tap (slot i)
def lag (P w : Word) (i : Nat) := (-ray P w i-1).toNat
def start (P w : Word) (i : Nat) := due P w i (TrackTriplet.arm P w i)*scale 1
def next (P w : Word) (i : Nat) := other (start P w i) (Pulse.Pair.span P w 1 i)
def race (x : Row) (t q : Nat) := wins (probe x t) (probe x (other t q)) q

theorem boundsAt (P w : Word) (i : Nat) :
    5+3*i≤lag P w i ∧ lag P w i≤Pulse.Pair.span P w 1 i+6 ∧ ray P w i+↑(lag P w i)= -1 := by
  have a := depth P w (slot i)
  have e := floor P w (slot i)
  unfold lag ray Pulse.Pair.span
  unfold stepSize at e
  unfold slot at a e ⊢
  omega

theorem pulseAt (c : Clock) (j : Nat) (u : Word) :
    Signal c.x (c.P*(0+2^j*(body u/2+72))) (c.tap j) (u.headD false) := by
  constructor
  · have e := c.stride 0 j (body u/2+72)
    rw [Clock.zero,Pulse.parity] at e
    exact e
  intro k l
  have e := c.periodic 0 j (body u/2+72) k l
  rw [Clock.zero] at e
  exact e

theorem capture (h : Latch.Emitter P w H) (i : Nat) :
    Signal (row P w) (start P w i) (ray P w i) (TrackTriplet.samples P w i) := by
  let k := body (TrackTriplet.rest P w i)/2+72
  have z : TrackTriplet.first w+TrackTriplet.moment P w i+retry i=2^(3*i+1)*k := by
    rw [TrackUniform.stamp h,Nat.pow_succ,Nat.mul_assoc]
    have := twice (TrackTriplet.rest P w i)
    unfold k
    exact congrArg (Nat.mul (2^(3*i))) (by omega)
  have e : (2^(3*i+1)*k)*scale 1=0+2^(slot i)*k := by
    rw [Nat.zero_add,scale,slot,Nat.pow_add 2 (3*i+1) (12*1),Nat.mul_right_comm]
  rw [start,Pulse.dated,z,Nat.mul_assoc,e,TrackTriplet.valid h]
  have f := pulseAt (clock P w) (slot i) (TrackTriplet.rest P w i)
  rw [show (clock P w).x=row P w from rfl,show (clock P w).P=(gate P w).P from rfl] at f
  exact f

theorem complement (h : Latch.Emitter P w H) (i : Nat) :
    Signal (row P w) (next P w i) (ray P w i) (!TrackTriplet.samples P w i) := by
  have z : Ruler.frame (row P w) (next P w i) (ray P w i)=
      (!Ruler.frame (row P w) (start P w i) (ray P w i)) ∧
      ∀k>ray P w i,Ruler.frame (row P w) (next P w i) k=Ruler.frame (row P w) (start P w i) k := by
    rw [next,start,Pulse.dated,Nat.mul_assoc]
    exact Pulse.Pair.second (clock P w) _ (slot i)
  have s := capture h i
  constructor
  · rw [z.1,s.1]
    cases row P w (ray P w i) <;> simp
  intro k d
  exact (z.2 k d).trans (s.2 k d)

theorem watches (h : Latch.Emitter P w H) (i : Nat) :
    Prompt (probe (row P w) (start P w i)) (lag P w i-5) (TrackTriplet.samples P w i) ∧
    Prompt (probe (row P w) (next P w i)) (lag P w i-5) (!TrackTriplet.samples P w i) := by
  obtain ⟨u,_,d⟩ := boundsAt P w i
  exact ⟨prompt (capture h i) d (by omega),prompt (complement h i) d (by omega)⟩

theorem winner (h : Latch.Emitter P w H) (i : Nat) :
    race (row P w) (start P w i) (Pulse.Pair.span P w 1 i)=TrackTriplet.samples P w i := by
  have f := watches h i
  have v := (boundsAt P w i).2.1
  have z := Pulse.Pair.long P w 1 i
  exact Pulse.Pair.won f.1 f.2 (by omega)

end Rule30.TrackChime.Short
