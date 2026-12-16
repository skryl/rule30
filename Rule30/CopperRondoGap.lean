import Rule30.CopperRondoWeight

/-! Interval arithmetic on the actual external queue reads. All low waits telescope modulo five. The variable length of the live tape drops out because the right edge stays aligned. -/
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

open Track.Latch.Bell (head head_phase)

private theorem shape (h : Emitter P v H) (i : Nat) :
    TrackClock.gap (trace P v false) i%5=
      TrackClock.wait (table P) i (Queue.limit (3*i) (line (table P) (Weave.input v) i))
        (heads (table P) (Weave.input v) i)%5 := by
  change TrackClock.gap (strobes (table P) (Weave.input v)) i%5=_
  rw [TrackClock.launchGap (p:=table P) (w:=Weave.input v) (h.ongoing i),Nat.mul_mod,scale,Nat.one_mul,Nat.mod_mod]

theorem low (h : Emitter P v H) (a : ¬High (initial P v) i) :
    TrackClock.gap (trace P v false) i%5=(4*speed i)%5 := by
  have f := Bool.eq_false_iff.mpr ((not_congr (Track.Latch.Bell.head P v i)).mpr a)
  rw [shape h,f,TrackClock.wait,TrackClock.headSkip,Queue.production,if_neg (by decide),
    Queue.body,Nat.mul_zero,speed]
  omega

theorem high (h : Emitter P v H) (a : High (initial P v) i) (z : i%8≠5) :
    TrackClock.gap (trace P v false) i%5=(2*speed i+digest (i%8))%5 := by
  have l : 2^(Queue.limit (3*i) (line (table P) (Weave.input v) i))%5=1 := by
    have g := Track.Latch.Span.aligned h i
    unfold Track.Latch.Span.original at g
    apply four
    unfold Queue.limit
    omega
  rw [shape h,(Track.Latch.Bell.head P v i).mpr a,TrackClock.wait,Queue.skip,if_pos rfl,
    Queue.production,if_pos rfl,head_phase,Nat.add_mod,Nat.add_mod (2^(3*i)),
    Nat.mul_mod (2^(Queue.limit _ _)),l,stamp P i z,Nat.one_mul,speed]
  omega

private theorem sum (f : Nat → Nat) (r : ∀j,f j<f (j+1)) (i n b : Nat)
    (u : TrackClock.gap f i%5=(2*speed i+b)%5)
    (a : ∀k,i<k → k<i+(n+1) → TrackClock.gap f k%5=(4*speed k)%5) :
    (f (i+(n+1))-f i)%5=(2*speed (i+(n+1))+speed i+b)%5 := by
  induction n with
  | zero => rw [show 0+1=1 from rfl,next];unfold TrackClock.gap at u;omega
  | succ n ih =>
    specialize ih (fun k l d => a k l (by omega))
    specialize a (i+(n+1)) (by omega) (by omega)
    have e : f i≤f (i+(n+1)) := by
      clear ih a
      induction n with
      | zero => exact Nat.le_of_lt (r _)
      | succ n ih => rw [←Nat.add_assoc];exact Nat.le_trans ih (Nat.le_of_lt (r _))
    rw [TrackClock.gap] at a
    rw [←Nat.add_assoc,next]
    have := r (i+(n+1))
    omega

theorem observed (h : Emitter P v H) (a : Adj (initial P v) i j) (z : i%8≠5) :
    (trace P v false j-trace P v false i)%5=
      (2*speed j+speed i+digest (i%8))%5 := by
  obtain ⟨u,_,l,b⟩ := a
  obtain ⟨n,rfl⟩ : ∃n,j=i+(n+1) := ⟨j-i-1,by omega⟩
  exact sum _ (Track.Latch.Clock.rising P v false) i n _ (high h u z)
    (fun k p q => low h (b k p q))

end Rule30.Copper.Rondo
