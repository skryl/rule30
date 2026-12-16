import Rule30.CopperSoloWalker

/-! One fixed travel delay places every literal sample on a station return. The header prefix removes rate calibration from the receiver. -/
namespace Rule30.Copper.Solo
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial seed table)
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

def clock (P v : Word) (i : Nat) := 524287+time (table P) (Weave.input v) i

theorem supplied (P v : Word) : Meter.Schedule (clock P v) := by
  refine ⟨?_,fun k => Nat.add_lt_add_left (strict _ _ k) _⟩
  intro k
  have f := Meter.divides (Meter.latchWide P)
  have g : 524288 ∣ (plate (table P) (Weave.input v)).P := by
    rw [period]
    exact Nat.dvd_mul_left_of_dvd f _
  rw [clock,time,tickAt,←Nat.add_assoc,Nat.add_right_comm]
  exact Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_mul_right_of_dvd g _)

theorem delay (P v : Word) (i : Nat) :
    (plate (table P) (Weave.input v)).P*pause i%7=2*waits (i%8)%7 := by
  rw [period,Nat.mul_mod,Nat.mul_mod (scale _),aligned,Track.Latch.Bell.scale,pause,
    Nat.pow_add,Nat.mul_mod (2^(3*i)*2^2),Nat.mul_mod (2^(3*i)),TrackClock.eight]
  change 4*(4*(waits (i%8)%7)%7)%7=_
  omega

def base (P v : Word) := 524288+(plate (table P) (Weave.input v)).P*Queue.launch 0 (Weave.input v)

theorem expression (h : Emitter P v H) (i : Nat) :
    clock P v i=base P v+scale (Weave.input v)*trace P v false i+
      (plate (table P) (Weave.input v)).P*pause i := by
  let p := table P
  let w := Weave.input v
  have y : line p w i≠[] := h.ongoing _
  rw [clock,time,tickAt,moment,same p w y]
  change 524287+((plate p w).P*(Queue.launch 0 w+
      (ForwardLoom.Spur.Walker.hands p w.length ((Queue.code p).row w) i).elapsed+
      Queue.skip (3*i) false+pause i)+1)=base P v+scale w*strobes p w i+(plate p w).P*pause i
  rw [Nat.mul_add,Nat.add_assoc (Queue.launch 0 w),Nat.mul_add,TrackClock.strobes,
    ForwardLoom.Spur.Walker.time,←Nat.mul_assoc (scale w),←period,base]
  unfold p w
  omega

theorem time_mod (h : Emitter P v H) (i : Nat) :
    clock P v i%7=(base P v+trace P v false i+2*waits (i%8))%7 := by
  have d : scale (Weave.input v)*trace P v false i%7=trace P v false i%7 := by
    rw [Nat.mul_mod,aligned,Nat.one_mul,Nat.mod_mod]
  have t := delay P v i
  rw [expression h]
  omega

theorem ordered (f : Nat → Nat) (r : ∀j,f j<f (j+1)) (a : i<j) : f i<f j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (show i≤j by omega) with e|e
    · rw [e];exact r _
    exact Nat.lt_trans (ih e) (r _)

def tone (p d : Nat) :=
  (Track.Latch.Bell.tone p d+14+2*waits ((p+d)%8)-2*waits p)%7

theorem difference (t : Tuned P) (h : Emitter P v H) (a : Adj (initial P v) i j) :
    (clock P v j-clock P v i)%7=tone (i%8) (j-i) := by
  have l := a.2.2.1
  have x := time_mod h i
  have y := time_mod h j
  have z := Track.Latch.Bell.value t h false a
  have e := ordered _ (supplied P v).later l
  have f := ordered _ (Track.Latch.Clock.rising P v false) l
  have u : waits (i%8)≤4 := (by decide : ∀p : Fin 8,waits p.val≤4) ⟨_,by omega⟩
  rw [tone,show (i%8+(j-i))%8=j%8 by omega]
  omega

end Rule30.Copper.Solo
