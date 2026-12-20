import Rule30.TrackSpoolSpindleAxleBankSplice

/-!
Time and space coordinates for the whole bank. The controller enters
the first record as trit 0/1, visits one guard per input, and restores
the trit 1/2 convention of the stationary detector. All addresses
depend only on geometry, never on the value of the control or data.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Bank
open Weighted (Op Q cells)
open Watch.Four.Rail (Same)
open Ruler (frame background)
open Station (Beats)
open Square (duration finish)
set_option maxHeartbeats 1050000
set_option maxRecDepth 6100

def beginAt (T n : Nat) := T+12*gap T n+beginTime
def endAt (T n : Nat) := beginAt T n+(time n+endTime)
def register (T n : Nat) := start (port T n)
def target (T n : Nat) := stop (line (register T n) n)

theorem padsScore (g : Nat) (q : Q) :
    duration (pads g) q=12*g ∧ cells (pads g)=20*g ∧ finish (pads g) q=q := by
  induction g with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ g ih =>
    rw [pads,List.replicate_succ,←pads,duration,cells,finish,
      show Weighted.units Weighted.pad q=1 by rfl,show Weighted.act Weighted.pad q=q by rfl,
      show Weighted.width Weighted.pad=20 by rfl,ih.1,ih.2.1,ih.2.2]
    exact ⟨by omega,by omega,rfl⟩

theorem ordered (T n : Nat) :
    T<beginAt T n ∧ beginAt T n<endAt T n ∧ target T n<register T n ∧ register T n<0 := by
  have p := (distances T n).2.2
  unfold endAt beginAt beginTime endTime target stop line register start
  omega

theorem aligned {T : Nat} (g : Beats T) (n : Nat) : Beats (endAt T n) := by
  unfold Beats at g ⊢
  unfold endAt beginAt gap time beginTime endTime
  omega

variable {x : Row} {T L : Nat} {w : List Entry} {b : Bool}

def Boot (x : Row) (T L : Nat) (b : Bool) :=
  Same x background (-↑(22*T:Nat)) ∧ Beats T ∧ Launch (frame x T) 0 L (!b)

theorem openBank (h : Weighted.Ready (frame x T) 0 (Ruler.pulse (!b))
    (pads (gap T w.length)++script w)) :
    State (frame x (beginAt T w.length)) (register T w.length) b w := by
  have s := consume (pads (gap T w.length)) h
  have z := padsScore (gap T w.length) (Ruler.pulse (!b))
  rw [z.1,z.2.1,z.2.2,←Ruler.add,show (0:Int)-↑(20*gap T w.length:Nat)=port T w.length by
    unfold port;omega] at s
  rw [beginAt,Ruler.add,register]
  exact enter s

theorem Boot.loaded (h : Boot x T L b) (w : List Entry) :
    State (frame (plant x T w) (beginAt T w.length)) (register T w.length) b w :=
  openBank (launch h.1 h.2.1 h.2.2 w)

theorem Boot.blank (h : Boot x T L b) (w : List Entry) (u : Nat) (l : T≤u) :
    Pulse.Blank (frame (plant x T w) u) L := by
  intro i e
  rw [clean _ _ _ _ _ (by have := (distances T w.length).2.2;omega),
    ←Nat.add_sub_of_le l,Ruler.add]
  exact Pulse.front h.2.2.2 _ _ e

theorem Boot.output (h : Boot x T L b) (w : List Entry) :
    Launch (frame (plant x T w) (endAt T w.length))
      (target T w.length) L (!(eval w b)) := by
  have g := (h.loaded w).out
  rw [←Ruler.add] at g
  exact ⟨g,h.blank w _ (by have := ordered T w.length;omega)⟩

theorem Boot.station (h : Boot x T L b) (w : List Entry) (n : Nat) :
    let y := view (plant x T w) (target T w.length)
    Station.reports (Station.instrument y (endAt T w.length) n) ↔ eval w b=true := by
  let y := view (plant x T w) (target T w.length)
  have v := h.output w
  have g := aligned h.2.1 w.length
  have s : Launch (frame y (endAt T w.length)) 0
      (Axle.width (target T w.length) L) (!(eval w b)) := by
    rw [show y=view _ _ by rfl,focus]
    exact ⟨v.near,v.blank⟩
  have a : Same y background (-↑(22*endAt T w.length:Nat)) := by
    rw [←Int.zero_sub]
    apply restore
    rw [Station.steady g,show y=view _ _ by rfl,focus]
    exact left v
  exact Station.detector g a s n

end Rule30.TrackSpool.Spindle.Axle.Bank
