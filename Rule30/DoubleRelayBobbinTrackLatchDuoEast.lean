import Rule30.DoubleRelayBobbinTrackLatchDuoMass

/-! Every literal Duo strobe has arbitrarily many copies on its own
ray. A delay of 28 periods per copy preserves the residue modulo
seven and all raw cells on or east of the sampled ray. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur
set_option Elab.async false

variable (P v : Word)

def row := (TrackOrigin.literal (program P)).row (tape v)
def gate := TrackOrigin.board (program P) (tape v)
def stepSize (i : Nat) := (gate P v).P * 2^(3*i)
def tick (i : Nat) := TrackOrigin.dates (program P) (tape v) i
def delay (i k : Nat) := 28*stepSize P v i*k
def date (i k : Nat) := tick P v i+delay P v i k
def site (i k : Nat) : Int := (gate P v).tap (3*i+1)+↑(date P v i k)
def opening (i : Nat) := Queue.launch 0 (tape v) +
  (TrackOrigin.hands (program P) (tape v).length (TrackOrigin.source (program P) (tape v)) i).elapsed +
  Queue.skip (3*i) false

theorem clock (i : Nat) : tick P v i=(gate P v).P*opening P v i+1 := by
  rw [tick,TrackOrigin.dates,TrackOrigin.age,TrackOrigin.pulse]
  unfold TrackOrigin.source
  rw [TrackOrigin.identified]
  simp only [opening,gate,TrackOrigin.source,Nat.mul_add]
  omega

theorem returned (i k : Nat) :
    date P v i k=(gate P v).P*(opening P v i+2^(3*i+2)*(7*k))+1 := by
  rw [date,clock,Nat.mul_add,Nat.add_right_comm _ 1,delay,stepSize,Nat.pow_add,
    show 28=2^2*7 from rfl]
  ac_rfl

theorem frame (i k : Nat) :
    Ruler.frame (row P v) (date P v i k)=(gate P v).stream (opening P v i+2^(3*i+2)*(7*k)) := by
  rw [row,TrackOrigin.literalRow,returned,(gate P v).fromSeed]
  rfl

theorem east (i k : Nat) (a : Int) (l : site P v i 0≤a) :
    run (row P v) (date P v i k) (a+↑(delay P v i k)) =
      run (row P v) (date P v i 0) a := by
  have e : date P v i 0=tick P v i := by simp [date,delay]
  rw [site,e] at l
  have x := (gate P v).periodic (opening P v i) (3*i+2) (7*k) (a-↑(tick P v i))
    (by have := (gate P v).decreasing (show 3*i+1<3*i+2 by omega);omega)
  have y := frame P v i 0
  simp only [Nat.mul_zero,Nat.add_zero] at y
  rw [←frame,←y,Ruler.frame,Ruler.frame,e,Int.sub_add_cancel] at x
  rw [e,show a+↑(delay P v i k)=a-↑(tick P v i)+↑(date P v i k) by unfold date;omega]
  exact x

theorem base (i : Nat) :
    run (row P v) (date P v i 0) (site P v i 0)=samples P v true i := by
  rw [samples,if_pos rfl,TrackOrigin.site]
  unfold TrackOrigin.source
  rw [TrackOrigin.identified]
  simp only [row,site,date,delay,tick,Nat.mul_zero,Nat.add_zero,gate,TrackOrigin.dates,
    Int.natCast_add,TrackOrigin.source]
  congr 1
  omega

theorem copy (i k : Nat) :
    run (row P v) (date P v i k) (site P v i k)=samples P v true i := by
  have u := east P v i k _ (Int.le_refl _)
  rw [show site P v i 0+↑(delay P v i k)=site P v i k by
    simp only [site,date,delay,Nat.mul_zero,Nat.add_zero,Int.natCast_add,Int.add_assoc]] at u
  exact u.trans (base P v i)

theorem mod7 (i k : Nat) : date P v i k%7=tick P v i%7 := by
  rw [date,delay,Nat.mul_assoc];omega

variable {P v} {H : Prop}
theorem physical (_h : Emitter P v H) (i k : Nat) :
    run (row P v) (date P v i k) (site P v i k)=samples P v true i := copy P v i k

theorem bit (h : Emitter P v H) (i k : Nat) :
    run (row P v) (date P v i k) (site P v i k)=heads (program P) (tape v) i :=
  (physical h i k).trans (actual h true i)

theorem period (t : Tuned P) (v : Word) :
    (gate P v).P=2^((tape v).length+1+(384*P.length+476)) := by
  rw [gate,TrackOrigin.scale,clock_size P t,←Nat.pow_add]

theorem lattice (t : Tuned P) (v : Word) (i k : Nat) :
    date P v i k%1048576=1 := by
  have h : 1048576∣(gate P v).P := by
    rw [period t]
    exact Nat.pow_dvd_pow 2 (show 20≤_ by omega)
  rw [returned,Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd h _)]

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East
