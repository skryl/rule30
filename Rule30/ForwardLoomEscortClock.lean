import Rule30.ForwardLoomEscortStage

/-! Splice any dyadic raw clock at any proposed aperture.
The continuing Queue and the alarm use the same ordinary orbit. -/
namespace Rule30.ForwardLoom.Escort
open Weave (Script score)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Ruler (frame)

variable (w : Script) (k t : Nat) (q : Clock) (a : Nat)

def origin := key w t-↑t
def offset := q.tap a-origin w t
def feed : Row := fun i => q.x (i+offset w t q a)
def panel := stage w k t (feed w t q a)
def summit := q.d-offset w t q a

theorem limits : edge w k t≤origin w t ∧ origin w t≤summit w t q a := by
  constructor
  · have := distance w t
    unfold edge top origin key Scale.pin
    omega
  unfold summit offset Clock.tap
  omega

theorem native (u : Nat) (i : Int) :
    run (feed w t q a) u i=run q.x u (i+offset w t q a) := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem trace (u : Nat) (i : Int) (h : origin w t≤i) :
    frame (panel w k t q a) u i=frame q.x u (i+offset w t q a) := by
  rw [panel,kept _ _ _ _ _ _ h,frame,native,frame]
  congr 1
  omega

theorem initial (i : Int) (h : origin w t≤i) : panel w k t q a i=q.x (i+offset w t q a) := by
  simpa only [Ruler.origin] using trace w k t q a 0 i h

variable {r : Nat} (p : q.P=2^r)

def clock (p : q.P=2^r) : Clock where
  x := panel w k t q a
  d := summit w t q a
  P := q.P
  E := q.E
  H := by
    intro i hi
    have g := (limits w k t q a).2
    rw [trace _ _ _ _ _ _ _ (by omega),initial _ _ _ _ _ _ (by omega),
      q.H _ (by unfold summit at hi;omega)]
  B u := (summit w t q a-inspect (edge w k t) (2^(r+u))).toNat
  L u := by
    obtain ⟨b,c⟩ := limits w k t q a
    have g := interior (edge w k t) (2^(r+u))
    rw [p,←Nat.pow_add,show summit w t q a-↑(summit w t q a-
      inspect (edge w k t) (2^(r+u))).toNat=inspect (edge w k t) (2^(r+u)) by omega]
    exact (wall w k t (feed w t q a)).changed _

theorem selected : (clock w k t q a p).tap a=origin w t := by
  apply Rightmost.unique ((clock w k t q a p).change a)
  have h := q.change a
  change Rightmost (frame (panel w k t q a) (q.P*2^a)) (panel w k t q a) (origin w t)
  constructor
  · rw [trace _ _ _ _ _ _ _ (by omega),initial _ _ _ _ _ _ (by omega),
      show origin w t+offset w t q a=q.tap a by unfold offset;omega]
    exact h.1
  intro i hi
  rw [trace _ _ _ _ _ _ _ (by omega),initial _ _ _ _ _ _ (by omega)]
  exact h.2 _ (by unfold offset;omega)

theorem table (n : Nat) : (clock w k t q a p).table n (panel w k t q a)=q.table n q.x := by
  unfold Clock.table
  congr 1
  funext i
  change frame (panel w k t q a) (q.P-1) (summit w t q a+1+↑i.val)=_
  have g := (limits w k t q a).2
  rw [trace _ _ _ _ _ _ _ (by omega)]
  congr 1
  unfold summit
  omega

theorem contact :
    run (panel w k t q a) t (key w t)=frame q.x t (q.tap a) := by
  rw [←show origin w t+↑t=key w t by unfold origin;omega]
  change frame (panel w k t q a) t (origin w t)=_
  rw [trace _ _ _ _ _ _ _ (by omega),offset]
  congr 1
  omega

theorem test :
    Scale.detector.eventually (panel w k t q a) ↔ score w (frame q.x t (q.tap a))<k := by
  rw [panel,physical,native,frame]
  rw [show key w t+offset w t q a=q.tap a+↑t by unfold offset origin;omega]

end Rule30.ForwardLoom.Escort
