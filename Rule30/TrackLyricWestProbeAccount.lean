import Rule30.TrackLyricWestProbeCapture

/-! The state at every noninitial command consists exactly of a
zero timer and the uniform fresh word. -/
namespace Rule30.TrackLyric.West.Probe.Sync
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

def station (p : CTS.Program) (f : Nat → Pair) (N T : Nat) :=
  live p f (beginTime p N) (startDelay p N) (T-beginTime p N)
def arrives (p : CTS.Program) (w : Word) (k t : Nat) :=
  let T := date p w k t
  0<k ∧ large p w k ∧ beginTime p w.length≤T ∧
    station p (trace p w) w.length T=some (0,observed p w k t)

variable {p : CTS.Program} {P v w : Word} {k n t i d r : Nat}
  {f : Nat → Pair} {y : List Pair} {a : Bool}

theorem start (P v : Word) :
    arrives (table P) (true::v) 1 (Clock.boot (table P) (true::v).length) := by
  let p := table P
  let w := true::v
  have b := boot (Clock.start P v).1 rfl
  have g := startAt (trace p w) b.2
  have l : beginTime p w.length≤firstDate p w.length := Nat.le_of_lt b.1
  have e : beginTime p w.length+startDelay p w.length=firstDate p w.length :=
    Nat.add_sub_of_le l
  change live p (trace p w) _ _ _=some (0,capture p (trace p w) w.length 1
    (beginTime p w.length+startDelay p w.length)) at g
  rw [e] at g
  exact ⟨by decide,opensWide P v,l,g⟩

theorem resume (e : station p f n t=some (0,y)) (l : beginTime p n≤t)
    (z : reply p y=some d) (m : fit d (depth p n i)) (g : t+d=r) :
    station p f n r=some (0,capture p f n i r) := by
  have a := renew (j:=t-beginTime p n) e z m
  rw [show t-beginTime p n+d=r-beginTime p n by omega,
    Nat.add_sub_of_le (show beginTime p n≤r by omega)] at a
  exact a

theorem step (o : opening p w k t) (g : arrives p w k t) (b : w≠[])
    (e : line p w k=a::v) : arrives p w (k+1) (t+period p*Queue.cost p (3*k) a v) := by
  obtain ⟨a,l,m,h⟩ := g
  obtain ⟨z,q⟩ := advance o a l b e
  have u := between o a (Clock.advance o e) q
  exact ⟨Nat.succ_pos _,grown l,by rw [←q];omega,resume h m z u q⟩

theorem every (o : opening (table P) (true::v) k t) (a : 0<k) :
    arrives (table P) (true::v) k t := by
  unfold opening at o
  induction o with
  | start => contradiction
  | @next j r d g e ih =>
    by_cases z : j=0
    · subst j
      have h := Contact.Open.unique (Contact.Open.next g e) (Clock.start P v).1
      rw [h];exact start P v
    have l := g.arrival
    rw [←line] at l
    rw [l] at e
    cases b : line (table P) (true::v) j with
    | nil =>
      rw [b] at e
      have := ((Queue.last ..).mp e).1
      contradiction
    | cons x y =>
      rw [b] at e
      obtain ⟨_,rfl⟩ := (Queue.step ..).mp e
      rw [Queue.ticks,l,(Queue.hardware ..).1]
      exact step g (ih (by omega)) (by simp) b

end Rule30.TrackLyric.West.Probe.Sync
