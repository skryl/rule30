import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardField

/-!
Compare the full cone of the probe with the dormant field from
a checkpoint on the current command. This covers every time up
to the final 235 ticks without a bound on the initial delay.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open Ruler (frame)
open Packet (Has evolve)
open Zero (Pending)
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800

def pos (j : Int) (D t : Nat) := j + ↑D - ↑t - 92
def lane (x y : Row) (j : Int) (T : Nat) :=
  Port.mount (line x j (length T)) y (west j (length T)) (nominal T)
def edge (j : Int) (T : Nat) := west j (length T)

variable {x y : Row} {j : Int} {t T k n a b : Nat} {v : Bool}

theorem untouched (h : Pending x j (T+wait n v) true) (d : 12∣T)
    (l : k≤length T) (p : 12∣a) (r : a≤T+216*k)
    {i : Int} (w : edge j T-24≤i) (e : i+2*↑b<west j k) :
    frame (lane x y j T) (a+b) i=frame (field j) b i := by
  have f := (through h (by unfold wait;omega) l).1.keep (a/12) (by omega)
  rw [show 12*(a/12)=a by omega] at f
  have q : Agree (lane x y j T) (line x j (length T)) (edge j T-24) :=
    fun _ z=>if_neg (by unfold edge at z;omega)
  rw [Ruler.add]
  apply light_cone
  intro u lb ub
  rw [q.front _ _ (by omega),f _ (by omega)]
  apply onboard (literal _ _ _)
  · unfold edge west at *
    omega
  unfold west at *
  omega

theorem checkpoint (D t : Nat) (d : 12∣D) (l : t+92≤nominal D) :
    ∃a b k : Nat, k≤length D ∧ 12∣a ∧ a≤D+216*k ∧ t=a+b ∧
      nominal D-t+2*b<326*(length D-k)+65 := by
  unfold nominal at *
  by_cases r : t≤D
  · refine ⟨12*(t/12),t%12,0,by omega,by omega,by omega,by omega,?_⟩
    unfold length
    omega
  refine ⟨D+216*((t-D)/216),(t-D)%216,(t-D)/216,by omega,?_,by omega,by omega,by omega⟩
  omega

theorem early (h : Pending x j (T+wait n v) true) (d : 12∣T) (y : Row)
    (l : t+92≤nominal T) :
    Quiet (frame (lane x y j T) t) (pos (edge j T) (nominal T) t) := by
  obtain ⟨a,b,k,u,p,r,e,g⟩ := checkpoint T t d l
  rw [e]
  refine (clear j _ b).copy ?_
  intro i m f
  apply untouched h d u p r
  · unfold pos at m
    omega
  unfold pos edge west at *
  omega

theorem runup (h : Pending x j (T+wait n v) true) (d : 12∣T) (y : Row)
    (i : Int) (w : edge j T-24≤i) (e : i<edge j T+86) :
    frame (lane x y j T) (nominal T-96) i=field j i := by
  have u : 2≤length T := by unfold length;omega
  let k := length T-1
  let a := T+216*k
  have q := untouched h d (y:=y) (k:=k) (a:=a) (b:=120) (by unfold k;omega)
    (by unfold a;omega) (Nat.le_refl _) w (by unfold edge k west at *;omega)
  rw [show a+120=nominal T-96 by unfold nominal a k;omega,subperiod,
    show 120%12=0 by rfl,Ruler.origin] at q
  exact q

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
