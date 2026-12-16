import Rule30.DoubleRelayBobbinTrackLatchDuoEastPilot

/-! Fix the packet origin from the input geometry and command index.
The two orientation bits are present in a strictly earlier calibration
row, independent of the current tape. The calibration is itself an
unconditional high, so it cannot authenticate the command date. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Preview
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Quiet.Beam (Packet)
open Pilot (west skew vertical)
set_option Elab.async false

variable (P v : Word)

def time (i : Nat) := (gate P v).P*(2^(3*i)*10)+1
def pin (i : Nat) : Int := (gate P v).tap (3*i+1)+↑(time P v i)
def bits (i : Nat) := west (row P v) (time P v i) (pin P v i)

def shift (i : Nat) := if 16≤i then skew 7 (bits P v i) else 0
def stampAt (i k : Nat) := date P v i (4*k)+shift P v i
def point (i k : Nat) := site P v i (4*k)+↑(shift P v i)
def signal (i k : Nat) :=
  Packet (row P v) (stampAt P v i k) (point P v i k) (vertical (bits P v i))

theorem prior (i : Nat) {k : Nat} (l : 0<k) :
    time P v i<date P v i (4*k) ∧ pin P v i<site P v i (4*k) := by
  have a : time P v i=stepSize P v i*10+1 := by rw [time,stepSize,Nat.mul_assoc]
  have b := Nat.mul_le_mul_left (28*stepSize P v i) (by omega : 1≤4*k)
  have := radius P v i
  rw [pin,site,a,date,delay];omega

theorem clock (i : Nat) :
    Ruler.frame (row P v) (time P v i)=(gate P v).stream (2^(3*i)*10) := by
  rw [row,TrackOrigin.literalRow,time,(gate P v).fromSeed]
  rfl

theorem preview (i : Nat) :
    Quiet.Beam (row P v) (time P v i) (pin P v i) true (3*i+3) := by
  constructor
  · change Ruler.frame _ _ _=_
    rw [clock]
    have h := (Queue.Lamp.head (gate P v) (3*i) [true]).mpr rfl
    rw [Queue.formula,TrackClock.headSkip,
      show Queue.body [true]+1=7 from rfl] at h
    rwa [show 2^(3*i)*10=2^(3*i)*7+3*2^(3*i) by omega]
  intro a l r
  have m := (radius P v i).1
  rw [pin,tap] at l r
  have b := (gate P v).periodic 0 (3*i+1) 5 (a-↑(time P v i)) (by rw [tap];omega)
  rw [Nat.zero_add,Nat.pow_succ,Nat.mul_assoc,←clock,Ruler.frame,Int.sub_add_cancel] at b
  rw [b,(gate P v).fromSeed,Nat.mul_zero,Nat.zero_add,Ruler.frame]
  apply ((gate P v).e.start.after 1).2
  rw [show (gate P v).e.site=0 from rfl]
  omega

theorem calibration {i : Nat} (u : 16≤i) :
    Pilot.mark 7 (bits P v i) (row P v) (time P v i) (pin P v i) :=
  (Pilot.exact (preview P v i) (d:=7) (by omega) (by decide) rfl).mpr rfl

theorem residue (i k : Nat) : stampAt P v i k%7=tick P v i%7 := by
  have := mod7 P v i (4*k)
  unfold stampAt shift skew
  split <;> first | omega | split <;> omega

variable {P v} {H : Prop} {i : Nat}

theorem congruent (h : Emitter P v H) (b : samples P v true i=true) :
    ∃r,opening P v i=2^(3*i)*10+2^(3*i+4)*r := by
  rw [actual h] at b
  change (expanded P v i).headD false=true at b
  rw [stamp h i]
  cases e : expanded P v i with
  | nil => rw [e] at b; contradiction
  | cons c y =>
    rw [e,List.headD_cons] at b
    subst c
    refine ⟨Queue.body y/2,?_⟩
    rw [Queue.body,Bool.toNat_true,Nat.pow_add 2 (3*i) 4,Nat.mul_assoc,←Nat.mul_add]
    have := Queue.twice y
    exact congrArg (Nat.mul _) (by omega)

theorem held (h : Emitter P v H) (b : samples P v true i=true) (k : Nat) :
    west (row P v) (date P v i (4*k)) (site P v i (4*k))=bits P v i := by
  let q := gate P v
  have u := q.decreasing (show 3*i+1<3*i+2 by omega)
  have y := q.decreasing (show 3*i+2<3*i+3 by omega)
  have z := q.decreasing (show 3*i+3<3*i+4 by omega)
  obtain ⟨r,g⟩ := congruent h b
  have f (m : Int) (l : m≤2) :
      run (row P v) (date P v i 0) (site P v i 0-m)=
        run (row P v) (time P v i) (pin P v i-m) := by
    have a := q.periodic (2^(3*i)*10) (3*i+4) r (q.tap (3*i+1)-m) (by omega)
    have d := frame P v i 0
    simp only [Nat.mul_zero,Nat.add_zero,g] at d
    rw [←d,←clock,Ruler.frame,Ruler.frame] at a
    have eq (t : Int) : (gate P v).tap (3*i+1)+t-m=(gate P v).tap (3*i+1)-m+t := by omega
    rw [site,pin,eq,eq]
    exact a
  rw [Pilot.pilot]
  exact Prod.ext (f 1 (by decide)) (f 2 (by decide))

theorem all (h : Emitter P v H) (i k : Nat) :
    signal P v i k ↔ samples P v true i=true := by
  constructor
  · intro p
    rw [signal,stampAt,point,shift] at p
    by_cases l : 16≤i
    case neg =>
      rw [if_neg l,Nat.add_zero,Int.natCast_zero,Int.add_zero] at p
      exact ((corridor h i (4*k)).next (by omega)).1.symm.trans p.1.2.1
    rw [if_pos l] at p
    have e : skew 7 (bits P v i)≤7 := by unfold skew;split <;> omega
    have m := (corridor h i (4*k)).drift (skew 7 (bits P v i)) (by omega)
    exact ((Pilot.packet m (by omega) _).mp p).1
  intro b
  have u := Pilot.after16 h b
  rw [signal,stampAt,point,shift,if_pos u]
  exact (Pilot.exact (corridor h i (4*k)) (d:=7) (by omega) (by decide)
    (held h b k)).mpr b

theorem veto (h : Emitter P v H) (b : samples P v true i=true) (k : Nat) :
    ¬Pilot.mark 7 (bits P v i) (invert P v i) (delay P v i (4*k)) (site P v i (4*k)) := by
  have l := Pilot.after16 h b
  have e : skew 7 (bits P v i)≤7 := by unfold skew;split <;> omega
  have m := (changed h i (4*k)).drift (skew 7 (bits P v i)) (by omega)
  intro a
  have q := ((Pilot.packet m (by omega) _).mp a).1
  rw [b] at q
  exact Bool.false_ne_true q

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Preview
