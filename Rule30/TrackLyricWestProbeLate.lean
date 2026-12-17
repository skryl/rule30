import Rule30.TrackLyricWestProbeGeneration

/-! A generated contact whose entire input to the live decision
lies strictly after the original tape has been consumed. -/
namespace Rule30.TrackLyric.West.Probe.Roll
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1600

def fresh (p : CTS.Program) (w : Word) (k n t : Nat) (a : Bool) :=
  let N := w.length
  let s := Clock.boot p N
  let f := trace p w
  N<k ∧ opening p w k t ∧ (line p w k).head?= some a ∧
    Empty.tailAt p w k=n ∧ (∃r,opening p w N r ∧ r+radius p n<t) ∧
    (∃j,t=s+j ∧ walker p f s (N+12) j=some (full p f t n)) ∧
    receive p n (slice p f t n)=some a

variable {p : CTS.Program} {P w u v : Word} {k n t r : Nat}

theorem latestRead (o : opening p w k t) (l : large p w k)
    (d : n+3≤Empty.tailAt p w k) :
    period p*8^n+radius p (Empty.tailAt p w k)<t := by
  let i := Empty.tailAt p w k
  have f := Nat.mul_le_mul_left (unit p) (floor k (line p w k))
  rw [Nat.mul_left_comm,Nat.mul_left_comm _ 7] at f
  change 4*(unit p*8^i)≤_ at f
  have b := (measured o).1
  rw [units,Nat.mul_assoc 16] at b
  have g : 512*Queue.stamp p w≤16*(unit p*8^i)+512 := apart p l
  have u := Nat.mul_le_mul_left (unit p) (Nat.pow_le_pow_right (by decide : 0<8) d)
  rw [Nat.pow_add,show (8:Nat)^3=512 by rfl,←Nat.mul_assoc] at u
  change unit p*8^n*512≤unit p*8^i at u
  have z := Nat.mul_pos (nonzero p) (Nat.pow_pos (n:=n) (by decide : 0<8))
  change period p*8^n+radius p i<t
  rw [radius,units,Nat.mul_assoc,Nat.mul_assoc]
  omega

theorem passed (o : opening p w k t) :
    t≤period p*8^(Empty.tailAt p w k) := by
  have d := Nat.mul_le_mul_left (period p) (ceiling k (line p w k))
  have b := (measured o).1
  have z : 0<Queue.stamp p w := Nat.succ_pos _
  unfold Empty.tailAt
  omega

theorem useAt (o : opening (table P) (true::v) k t) (l : (true::v).length<k)
    (d : Empty.tailAt (table P) (true::v) (true::v).length+3≤
      Empty.tailAt (table P) (true::v) k)
    {a : Bool} (h : (line (table P) (true::v) k).head?=some a) :
    fresh (table P) (true::v) k (Empty.tailAt (table P) (true::v) k) t a := by
  have z : line (table P) (true::v) k≠[] := by
    intro e;rw [e] at h;contradiction
  have b : line (table P) (true::v) (true::v).length≠[] :=
    fun g => Nat.not_lt_of_le (Nat.le_of_lt l) (Empty.beforeEnd z g)
  obtain ⟨r,c⟩ := Track.Contact.opens (p:=table P) (w:=true::v) (n:=(true::v).length) b
  have y := every o (Nat.lt_of_le_of_lt (Nat.zero_le _) l)
  exact ⟨l,o,h,rfl,⟨_,c,Nat.lt_of_le_of_lt (Nat.add_le_add_right (passed c) _)
    (latestRead o y.1 d)⟩,y.2,(headAt o y.1).trans h⟩

end Rule30.TrackLyric.West.Probe.Roll
