import Rule30.CompassQueueFlareProbeResult

/-! The sampled cell is exactly a moving Queue tap. No register
input is supplied in addition to the moving row. -/
namespace Rule30.ForwardLoom.Switch.Probe
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Ruler (frame)

variable (w : Tape) (t : Nat) (q : Clock) (k : Nat)

def origin := pin w-↑t
def shift := q.tap k-origin w t
def feed : Row := fun i => q.x (i+shift w t q k)
def panel := board w (feed w t q k) t
def edge := q.d-shift w t q k

theorem limits : site0 w t≤origin w t ∧ origin w t≤edge w t q k := by
  constructor
  · dsimp [site0,origin,pin,contact,Toggle.atSite,site,due];omega
  unfold edge shift Clock.tap
  omega

theorem nativeRay (u : Nat) (i : Int) :
    run (feed w t q k) u i=run q.x u (i+shift w t q k) := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem ray (u : Nat) (i : Int) (h : origin w t≤i) :
    frame (panel w t q k) u i=frame q.x u (i+shift w t q k) := by
  rw [frame,panel,kept _ _ _ _ _ (by unfold origin at h;omega),nativeRay,frame]
  congr 1
  omega

theorem initial (i : Int) (h : origin w t≤i) : panel w t q k i=q.x (i+shift w t q k) := by
  simpa only [Ruler.origin] using ray w t q k 0 i h

variable {r : Nat} (p : q.P=2^r)

def clock (p : q.P=2^r) : Clock where
  x := panel w t q k
  d := edge w t q k
  P := q.P
  E := q.E
  H := by
    intro i hi
    have g := (limits w t q k).2
    rw [ray _ _ _ _ _ _ (by omega),initial _ _ _ _ _ (by omega),
      q.H _ (by unfold edge at hi;omega)]
  B j := (edge w t q k-inspect (site0 w t-77) (2^(r+j))).toNat
  L j := by
    obtain ⟨a,c⟩ := limits w t q k
    have g := interior (site0 w t-77) (2^(r+j))
    rw [p,←Nat.pow_add,
      show edge w t q k-↑(edge w t q k-inspect (site0 w t-77) (2^(r+j))).toNat=
        inspect (site0 w t-77) (2^(r+j)) by omega]
    exact (wall w (feed w t q k) t).changed _

theorem selected : (clock w t q k p).tap k=origin w t := by
  apply Rightmost.unique ((clock w t q k p).change k)
  have a := q.change k
  change Rightmost (frame (panel w t q k) (q.P*2^k)) (panel w t q k) (origin w t)
  constructor
  · rw [ray _ _ _ _ _ _ (by omega),initial _ _ _ _ _ (by omega),
      show origin w t+shift w t q k=q.tap k by unfold shift;omega]
    exact a.1
  intro i hi
  rw [ray _ _ _ _ _ _ (by omega),initial _ _ _ _ _ (by omega)]
  exact a.2 _ (by unfold shift;omega)

theorem table (n : Nat) : (clock w t q k p).table n (panel w t q k)=q.table n q.x := by
  unfold Clock.table
  congr 1
  funext i
  change frame (panel w t q k) (q.P-1) (edge w t q k+1+↑i.val)=_
  have g := (limits w t q k).2
  rw [ray _ _ _ _ _ _ (by omega)]
  congr 1
  unfold edge
  omega

theorem target (n : Nat) :
    run (feed w (q.P*n) q k) (q.P*n) (pin w)=q.row n (q.tap k) := by
  rw [nativeRay,Clock.row,frame]
  congr 1
  unfold shift origin
  omega

end Rule30.ForwardLoom.Switch.Probe
