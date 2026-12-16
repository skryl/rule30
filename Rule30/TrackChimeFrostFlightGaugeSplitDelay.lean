import Rule30.TrackChimeFrostFlightGaugeSplitHits

/-! Count masked matches only on appends. The final 15 or 16
ticks of the slower command clock require only a zero test. -/
namespace Rule30.TrackChime.Frost.Flight.Gauge.Split
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 500000

def Append (x : Row) (e : Int) (q : List Nat) (s k r : Nat) :=
  if k=0 then r=s else
    ∃p,Recent x e s p ∧ Hits (Match x e q p s) s (k*2) r

def Advance (x : Row) (e : Int) (q : List Nat) (s : Nat) (b : Bool) (k t : Nat) :=
  ∃r,Append x e q s k r ∧ Hits (Quiet x e q) r (if b then 16 else 15) t

variable {w u : Word} {i n : Nat} {b : Bool} {k : Nat}

theorem append (g : Online.At w i (b::u) n) (z : b=false → k=0) (r : Nat) :
    Append (Ribbon.row w) (Ribbon.edge w) (taps (3*i+1)) (Arm w i n) k r ↔
      r=Arm w i n+k*Online.period i (b::u) := by
  by_cases h : k=0
  · simp [Append,h]
  have e : b=true := by cases b <;> simp_all
  subst b
  rw [Append,if_neg h,Gauge.spacing,←Nat.mul_assoc k 2]
  constructor
  · rintro ⟨p,a,j⟩
    have v := omitted g a
    rw [(recent g _).mp a] at j v
    exact (hits (fun _ => split v) _).mp j
  intro y
  have p := (recent g _).mpr rfl
  exact ⟨_,p,(hits (fun _ => split (omitted g p)) _).mpr y⟩

theorem cold (g : Online.At w i (b::u) n) (k : Nat) :
    Quiet (Ribbon.row w) (Ribbon.edge w) (taps (3*i+1)) (Arm w i n+k*Online.period i (b::u)) := by
  rw [uniform]
  refine Nat.dvd_add ((uniform ..).mp (lower g)) (Nat.dvd_mul_left_of_dvd ?_ _)
  rw [Gauge.spacing]
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _

theorem advance (g : Online.At w i (b::u) n) (z : b=false → k=0) (t : Nat) :
    Advance (Ribbon.row w) (Ribbon.edge w) (taps (3*i+1)) (Arm w i n) b k t ↔
      t=Arm w (i+1) (Point.direct i n b+k*Online.period i (b::u)) := by
  have e : Arm w i n+k*Online.period i (b::u)+(if b then 16 else 15)*2^(3*i+1)=
      Arm w (i+1) (Point.direct i n b+k*Online.period i (b::u)) := by
    rw [Arm,Arm,Point.direct,stretched,show 2^(3*i+1)=unitAt i*2 from Nat.pow_succ ..]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
  rw [←e]
  constructor
  · rintro ⟨r,a,j⟩
    rw [(append g z _).mp a] at j
    exact (quietHits (cold g k) _).mp j
  intro y
  exact ⟨_,(append g z _).mpr rfl,(quietHits (cold g k) _).mpr y⟩

end Rule30.TrackChime.Frost.Flight.Gauge.Split
