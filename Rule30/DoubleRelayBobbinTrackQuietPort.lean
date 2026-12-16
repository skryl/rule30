import Rule30.DoubleRelayBobbinTrackQuietDock
import Rule30.DoubleRelayBobbinTrackQuietLead

/-! Place the preceding complement of an actual Quiet command on
the Solo gate. The record from site 73 is complete at unit cadence.
The preparation is for one externally chosen command index. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Port
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Solo
set_option Elab.async false

def shift (k t n : Nat) := Gate.entry t n-clock.tap (k+1)
def source (w : Word) (k t n : Nat) : Row := fun i => board w (i-shift k t n)
def put (w : Word) (k t n : Nat) := Dock.install t n (source w k t n)
def place (p : CTS.Program) (w : Word) (r : Nat → Nat) (k n : Nat) :=
  put w k (lead p w r k) n

variable (w : Word) (k t n : Nat)

theorem translated (s : Nat) (i : Int) :
    run (source w k t n) s i=run (board w) s (i-shift k t n) := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem unchanged (s : Nat) (i : Int) (h : position k s≤i) :
    run (put w k t n) s (i+shift k t n)=run (board w) s i := by
  unfold position at h
  rw [put,Dock.blind,Gate.rays _ _ _ _ _ (by unfold shift;omega),
    translated,Int.add_sub_cancel]

theorem boundary :
    (∀i<Gate.bound t n,put w k t n i=Quick.Seven.Library.Steer.wall 0 i) ∧
    (∀i>shift k t n,put w k t n i=false) := by
  have := margin k
  rw [put,Dock.blind]
  refine ⟨Gate.lower _ _ _,fun i l => ?_⟩
  rw [Gate.upper _ _ _ _ (by unfold shift at l;omega),source,blank _ _ (by omega)]

theorem actual :
    run (put w k t n) t (Gate.port t n)=ray (board w) k t := by
  have h := unchanged w k t n t (position k t) (Int.le_refl _)
  rwa [show position k t+shift k t n=Gate.port t n by unfold position shift Gate.entry;omega] at h

theorem contacts (s j : Nat) (hj : j≤k) :
    run (put w k t n) s (position j s+shift k t n)=ray (board w) j s := by
  apply unchanged
  unfold position
  rcases Nat.eq_or_lt_of_le hj with rfl|lt
  · omega
  have := clock.decreasing (show j+1<k+1 by omega)
  omega

theorem schedule (p : CTS.Program) (m : Nat) (r : Nat → Nat) (j : Nat) (l : j≤k) :
    let x : Row := fun i => put w k t n (i+shift k t n)
    tick p m x r j=tick p m (board w) r j ∧ signal p m x r j=signal p m (board w) r j := by
  let x : Row := fun i => put w k t n (i+shift k t n)
  have g (s : Nat) (i : Int) : run x s i=run (put w k t n) s (i+shift k t n) := by
    induction s generalizing i with
    | zero => rfl
    | succ s ih =>
      rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
      congr 2 <;> omega
  have e (s u : Nat) (a : u≤k) : ray x u s=ray (board w) u s := by
    rw [ray,g]
    exact contacts w k t n s u a
  have f : recover p m x r j=recover p m (board w) r j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [recover,recover,ih (by omega),e _ _ (by omega)]
  change tick p m x r j=_ ∧ signal p m x r j=_
  rw [signal,signal,tick,tick,f,e _ _ l]
  exact ⟨rfl,rfl⟩

theorem station (p : CTS.Program) (r : Nat → Nat) :
    let y := place p w r k n
    let a := lead p w r k
    run y a (Gate.port a n)= !(line p w k).headD false ∧
    (Welcome.seen y ↔ (line p w k).headD false=true) ∧
    (Welcome.seen y → Welcome.Arrival y (Welcome.arrival a n)) ∧
    (¬Welcome.seen y → Welcome.quiet y) := by
  dsimp only [place]
  rw [actual,before]
  let a := lead p w r k
  have d := Welcome.selected (source w k a n) a n
  dsimp only at d
  have b : run (source w k a n) a (Gate.port a n)= !(line p w k).headD false := by
    rw [translated,show Gate.port a n-shift k a n=clock.tap (k+1)+↑a by
      unfold shift Gate.entry;omega]
    exact before p w r k
  rw [b,Bool.not_eq_false'] at d
  rw [put,Dock.blind]
  exact ⟨rfl,d.2.2⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Port
