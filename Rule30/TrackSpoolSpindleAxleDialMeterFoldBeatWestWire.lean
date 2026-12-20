import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWest

/-!
The signed q2 deadline directly writes the accumulator on ray 15.
The translation preserves the same absolute carrier phase at the
far west for every data value, program length and delivery date.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Rule30.Transit.West
open Carrier (ray)
open Ruler (frame)
open Zero (Pending)
set_option maxRecDepth 5400
set_option maxHeartbeats 2400000

def goal (j : Int) (n : Nat) (w : Script) :=
  view (Gates.station n w) (15-(j-193))
def offset (j : Int) (n : Nat) := j-193-15+2*↑n
def base (x : Row) (j : Int) (t : Nat) (w : Script) :=
  Port.mount x (goal j (t+144) w) j t
def wire (x : Row) (j : Int) (t : Nat) (w : Script) :=
  view (base x j t w) (offset j (t+144))
def date (T m l : Nat) := epoch T m l+144
def shift (T m l : Nat) := offset (site T m l) (date T m l)
def join (x : Row) (T m : Nat) (u : ListOf) (w : Script) :=
  wire (Guard.beam x T m u) (site T m u.length) (epoch T m u.length) w
def home (x : Row) (T m l : Nat) := view x (-(shift T m l))

variable {x y : Row} {j : Int} {t T L m n : Nat} {v b : Bool} {u : ListOf}

theorem issued {w : Script}
    (left : ∀i,i<j-193 → frame y n i=goal j n w i)
    (d : frame y n (j-193)=b) :
    Loaded (view y (offset j n)) n w b := by
  have e (i : Int) : ray (view y (offset j n)) n i=frame y n (j-193-15+i) := by
    rw [ray,Guard.probe,offset,show j-193-15+2*↑n+(i-↑n)-↑n=j-193-15+i by omega]
  refine ready ?_ ?_
  · intro i l
    rw [e,left _ (by omega),goal,view,show 15-(j-193)+(j-193-15+i)=i by omega]
  rw [e,Int.sub_add_cancel,d]

theorem release (h : Pending x j (t+wait n v) true) (a : 12∣t) (w : Script) :
    Loaded (wire x j t w) (t+144) w (decide (n=0) && !v) := by
  obtain ⟨l,d⟩ := Port.release h a (goal j (t+144) w)
  exact issued l d

theorem feed (h : Bank.Boot x T L b) (d : 0≤count u b) (l : 0<m) (w : Script) :
    Loaded (join x T m u w) (date T m u.length) w (Guard.test u b) := by
  obtain ⟨a,p⟩ := across h m u d
  have z := release (Zero.pending p) a w
  have e : decide (m*(count u b).toNat=0)=decide (count u b=0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Nat.mul_eq_zero]
    omega
  rw [e] at z
  exact z

theorem eastern (x : Row) (T m : Nat) (u : ListOf) (w : Script) :
    Agree (home (join x T m u w) T m u.length) x 0 := by
  intro i l
  have a := (ordered T 0).2.2.2
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  rw [home,view,join,wire,view,shift,date,Int.add_neg_cancel_left,
    base,Port.mount,Drive.board,if_neg (by unfold site;omega),
    Guard.beam,Meter.mount,if_neg (by omega)]

theorem blank {i : Int} (h : Pulse.Blank x i) (l : 0≤i) (u : ListOf) (w : Script) :
    Pulse.Blank (join x T m u w) (i-shift T m u.length) := by
  intro r p
  have e := eastern x T m u w (r+shift T m u.length) (by omega)
  rw [home,view,show -(shift T m u.length)+(r+shift T m u.length)=r by omega] at e
  exact e.trans (h _ (by omega))

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
