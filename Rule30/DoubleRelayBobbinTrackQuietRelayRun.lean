import Rule30.DoubleRelayBobbinTrackQuietRelayFlip
import Rule30.DoubleRelayBobbinTrackQuietSteer

/-! The actual Quiet head steers the western gate and, independently,
produces the later recurring four-cell entrance words to the east.
A single-bit diagnostic at that head changes both outputs. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Packet (Has)
open Solo
set_option Elab.async false

variable (p : CTS.Program) (w : Word) (r : Nat → Nat) (k n : Nat)
def date := tick p w.length (board w) r k
def site := port (date p w r k) n
def shift := entry (date p w r k) n-clock.tap (k+1)
def upper : Row := fun i => board w (i-shift p w r k n)
def put := install (date p w r k) n (upper p w r k n)
def veto := edit (date p w r k) n (upper p w r k n)

theorem translated (s : Nat) (i : Int) :
    run (upper p w r k n) s i=run (board w) s (i-shift p w r k n) := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem preserves (s : Nat) (i : Int) (l : position k s≤i) :
    run (put p w r k n) s (i+shift p w r k n)=run (board w) s i := by
  rw [put,top _ _ _ _ _ (by unfold position at l;unfold shift;omega),
    translated,Int.add_sub_cancel]

theorem prior (s j : Nat) (l : j≤k) :
    run (put p w r k n) s (position j s+shift p w r k n)=ray (board w) j s := by
  apply preserves
  unfold position
  rcases Nat.eq_or_lt_of_le l with rfl|u
  · omega
  have := clock.decreasing (show j+1<k+1 by omega)
  omega

theorem finite :
    (∀i<Gate.bound (date p w r k+1) n,
      put p w r k n i=Quick.Seven.Library.Steer.wall 0 i) ∧
    (∀i>shift p w r k n,put p w r k n i=false) := by
  have := margin k
  refine ⟨lower _ _ _,fun i l => ?_⟩
  have a := preserves p w r k n 0 (i-shift p w r k n) (by unfold position;omega)
  rwa [run,run,Int.sub_add_cancel,blank _ _ (by omega)] at a

theorem input :
    run (upper p w r k n) (date p w r k) (site p w r k n)=(line p w k).headD false := by
  rw [translated,show site p w r k n-shift p w r k n=position k (date p w r k) by
    unfold position shift site entry;omega]
  exact retry_bits ..

theorem free :
    run (upper p w r k n) (date p w r k) (site p w r k n+1)=false := by
  rw [translated,show site p w r k n+1-shift p w r k n=position k (date p w r k)+1 by
    unfold position shift site entry;omega]
  exact (beam p w r k).2 _ (by unfold date;omega) (by unfold date;omega)

theorem face :
    let t := date p w r k
    let j := site p w r k n
    run (put p w r k n) t=fun i =>
      if i<j then target t n i else if i=j then (line p w k).headD false
      else TrackBeacon.pair (clock.tap (k+1)+(i-j)) := by
  dsimp only
  funext i
  split
  next l => exact bottom _ _ _ _ l
  next l =>
    rw [put,top _ _ _ _ _ (by unfold entry;unfold site at l;omega)]
    split
    next e => rw [e,input]
    next e =>
      rw [translated,show i-shift p w r k n=
        clock.tap (k+1)+(i-site p w r k n)+↑(date p w r k) by unfold shift site entry;omega]
      exact east (opening p w r k) _ (by omega)

theorem station :
    let x := put p w r k n
    let t := date p w r k
    let j := site p w r k n
    let b := (line p w k).headD false
    run x t j=b ∧ run x (t+1) j= !b ∧
    (Welcome.seen x ↔ b=true) ∧
    (Welcome.seen x → Welcome.Arrival x (Welcome.arrival (t+1) n)) ∧
    (¬Welcome.seen x → Welcome.quiet x) := by
  dsimp only
  rw [put,top _ _ _ _ _ (by unfold entry site;omega),input]
  have f := free p w r k n
  have g := active _ _ _ f
  have h := invert _ _ _ f
  unfold site at *
  have a := input p w r k n
  unfold site at a
  rw [a] at g h
  exact ⟨rfl,h,g⟩

theorem diagnostic :
    let x := put p w r k n
    let t := date p w r k
    let j := site p w r k n
    veto p w r k n t=Beam.veto x t j ∧
    ((∃s,Welcome.five (fun u => veto p w r k n u 73) s) ↔ ¬Welcome.seen x) :=
  ⟨vetoed ..,toggles _ _ _ (free p w r k n)⟩

def after (k m : Nat) := 2^(k+2)*m+Clash.delay k

theorem recurring (size : 3≤k) (m : Nat) :
    let u := after k m
    Has (run (put p w r k n) (date p w r k+u)) (site p w r k n+↑u) 4
      (Clash.code k ((line p w k).headD false)) := by
  intro u i l
  rw [show site p w r k n+↑u+↑i=position k (date p w r k+u)+↑i+shift p w r k n by
    unfold position site shift entry;omega,preserves _ _ _ _ _ _ _ (by omega)]
  rw [show date p w r k+u=late k (date p w r k) m+Clash.delay k by
    unfold u after late;omega]
  exact Clash.retry p w r size m i l

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay
