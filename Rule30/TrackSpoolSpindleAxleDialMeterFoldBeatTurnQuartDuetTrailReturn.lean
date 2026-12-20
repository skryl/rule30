import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetTrailSlots

/-!
The leading sweep is only the first use of each address. The
eastern return of the signed controller implies arbitrarily many
returns of both operations on *every* ray at or west of the
controller. The bound depends on the address.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Trail
open Ruler (frame)
set_option maxRecDepth 6600
set_option maxHeartbeats 3000000

def spacing (r : Int) := 196608*2^(2-r).toNat

theorem east (b : Bool) : Agree (frame (row b) 196608) (row b) 2 := by
  have e : exec (input b) 2=input b := by cases b <;> decide +kernel
  have q := (start b).after 2
  rw [e] at q
  exact q

theorem repeats (b : Bool) (r : Int) (t : Nat) :
    Agree (frame (row b) (t+spacing r)) (frame (row b) t) r := by
  have u : ∀j: Int,j<0 →
      Rule30.Cascade.frame (row b) 1 (0+196608) j=Rule30.Cascade.frame (row b) 1 0 j := by
    intro j l
    have e := east b (1-j) (by omega)
    rw [Rule30.Cascade.frame,Rule30.Cascade.frame,frame] at *
    rw [Nat.zero_add,show (1:Int)+↑(196608:Nat)-j=1-j+↑(196608:Nat) by omega,e,
      Rule30.run,Int.natCast_zero,Int.add_zero]
  intro i l
  have a := Rule30.Cascade.repeat_from_tail (row b) 1 0 196608 u (2-r).toNat t
    (1-i) (by omega)
  simp only [Rule30.Cascade.frame,Nat.zero_add] at a
  unfold frame spacing
  rwa [show (1:Int)+↑(t+196608*2^(2-r).toNat)-(1-i)=i+↑(t+196608*2^(2-r).toNat) by omega,
    show (1:Int)+↑t-(1-i)=i+↑t by omega] at a

theorem again (b : Bool) (r : Int) (t k : Nat) :
    Agree (frame (row b) (t+spacing r*k)) (frame (row b) t) r := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero];exact fun _ _=>rfl
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact fun i l=>(repeats b r _ i l).trans (ih i l)

theorem recurring (b : Bool) (r : Int) (l : r≤8) (v : Bool) :
    ∃t,t≤(3-r).toNat/2+16 ∧ ∀k,
      Used (frame (row b) (t+spacing r*k)) r v := by
  obtain ⟨t,q,h⟩ := delivered b r l v
  refine ⟨t,q,fun k=>consume ?_⟩
  have a := again b r t k
  rw [Issued,a r (by omega),a (r+1) (by omega),a (r+2) (by omega),a (r+3) (by omega)]
  exact h

theorem later (b : Bool) (r : Int) (l : r≤8) (v : Bool) (n : Nat) :
    ∃t,n<t ∧ Used (frame (row b) t) r v := by
  obtain ⟨t,_,h⟩ := recurring b r l v
  have e : 0<spacing r := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have := Nat.le_mul_of_pos_left (n+1) e
  exact ⟨_,by omega,h (n+1)⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Trail
