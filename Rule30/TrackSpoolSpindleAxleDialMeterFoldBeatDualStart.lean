import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatDual

/-!
The two-tick handoff puts the stationary detector two sites farther
west relative to the source. The same long guard still protects it.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
open Guard (nominal length Quiet differs mismatch)
open Zero (Pending)
open Ruler (frame)
open Packet (Has evolve)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4400

def pos (j : Int) (D t : Nat) := j+↑D-↑t-94
def lane (x y : Row) (j : Int) (T : Nat) :=
  mount (Guard.line x j (length T)) y (Guard.edge j T) (nominal T)

theorem front : ∀k : Fin 48,differs (evolve Guard.first k.val) (96-k.val) 2 := by decide +kernel
theorem rear : ∀k : Fin 96,48≤k.val →
    differs (evolve (Guard.near (12*(k.val/12))) (k.val%12)) (96-k.val) 2 := by decide +kernel

variable {x y : Row} {j : Int} {t T k n : Nat} {v : Bool}

theorem same (x y : Row) (j : Int) (T : Nat) :
    Agree (lane x y j T) (Guard.lane x y j T) (Guard.edge j T-144) := by
  intro i l
  change Drive.board _ _ (Guard.edge j T) _ _=Drive.board _ _ (Guard.edge j T) _ _
  rw [Drive.board,Drive.board]
  split
  · rename_i r
    unfold Drive.prep Zero.rewind
    apply HiddenTile.Birch.sameUnder _ _ _ _ (by omega)
    intro k g w
    rw [Drive.target,Drive.target,if_neg (by omega),if_neg (by omega)]
  rfl

theorem early (h : Pending x j (T+wait n v) true) (d : 12∣T) (y : Row)
    (l : t+92≤nominal T) :
    Quiet (frame (lane x y j T) t) (pos (Guard.edge j T) (nominal T) t) := by
  obtain ⟨a,b,k,u,p,r,e,g⟩ := Guard.checkpoint T t d l
  rw [e]
  refine (Guard.clear j _ b).copy ?_
  intro i m f
  rw [(same x y j T).front _ _ (by unfold pos at m;omega)]
  apply Guard.untouched h d u p r
  · unfold pos at m
    omega
  unfold pos Guard.edge Guard.west at *
  omega

theorem approach (h : Pending x j (T+wait n v) true) (d : 12∣T) (y : Row)
    (l : k<96) :
    Quiet (frame (lane x y j T) (nominal T-96+k)) (Guard.edge j T+2-↑k) := by
  suffices a : Quiet (frame (Guard.lane x y j T) (nominal T-96+k)) (Guard.edge j T+2-↑k) from
    a.copy (fun _ _ _ => (same x y j T).front _ _ (by omega))
  rw [Ruler.add]
  by_cases r : k<48
  · have u := Dial.advance (b:=178-2*k) (Guard.padded h d y) k (by omega)
    exact mismatch (d:=96-k) (e:=2) u (by omega) (by omega) (by omega) (front ⟨k,r⟩)
  have u := Dial.advance (b:=92-2*(k%12)) (Guard.placed h d y (k:=12*(k/12))
    (by omega) (by omega)) (k%12) (by omega)
  rw [←Ruler.add,show 12*(k/12)+k%12=k by omega] at u
  exact mismatch (d:=96-k) (e:=2) u (by omega) (by omega) (by omega) (rear ⟨k,l⟩ (by dsimp;omega))

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
