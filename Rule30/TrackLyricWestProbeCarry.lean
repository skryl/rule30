import Rule30.TrackLyricWestProbeLive

/-! The continuous bank is at a fresh port reset before every
genuine noninitial command of a complete eight-phase installation. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1750000
set_option maxRecDepth 1600

def starts (b : Bank) (p : CTS.Program) (w : Word) (k t : Nat) :=
  enter p (trace p w) b w.length (date p w k t) (interval p w.length k)

variable {p : CTS.Program} {P w v u : Word} {k t d : Nat} {a : Bool} {b : Bank}

theorem firstVisit (b : Bank) (o : opening p w 1 (Clock.boot p w.length)) :
    starts b p w 1 (Clock.boot p w.length) := by
  obtain ⟨l,h⟩ := boot o rfl
  have e := launchAt (beforeStart (trace p w) b (Nat.le_refl (beginTime p w.length)))
    (Nat.le_refl _) h
  have q : beginTime p w.length+startDelay p w.length=firstDate p w.length :=
    Nat.add_sub_of_le (Nat.le_of_lt l)
  rw [q] at e
  exact e

private theorem resumeAt {f : Nat → Pair} {T D V N h : Nat}
    (r : enter p f b N T D) (z : 0<D) (a : yes f ⟨T,D⟩=false)
    (e : T+d=V) (m : lag D<d) (u : delay p f ⟨T,D⟩=d-lag D)
    (i : fit (d-lag D) h) : enter p f b N V (3*2^h) := by
  obtain ⟨y,g⟩ := finishLive r z a
  rw [u] at g
  have := r.1
  have l := launchAt g (by omega) i
  rw [show T+lag D+(d-lag D)=V by omega] at l
  exact l

theorem extendVisit (o : opening (table P) (true::v) k t)
    (i : 0<k) (g : starts b (table P) (true::v) k t) (e : line (table P) (true::v) k=a::u) :
    starts b (table P) (true::v) (k+1)
      (t+period (table P)*Queue.cost (table P) (3*k) a u) := by
  have l := (every o i).2.1
  have h := (Sync.advance o i l (by simp) e).2
  obtain ⟨m,c,_⟩ := slack o i (Clock.advance o e) h
  exact resumeAt g (duration ..) (continues o i e).1 h m (freshWait o i l) c

theorem commanded (b : Bank) (o : opening (table P) (true::v) k t) (i : 0<k) :
    starts b (table P) (true::v) k t := by
  unfold opening at o
  induction o with
  | start => contradiction
  | @next j r d g e ih =>
    by_cases z : j=0
    · subst j
      have m := (Clock.start P v).1
      rw [Contact.Open.unique (Contact.Open.next g e) m]
      exact firstVisit b m
    have l := g.arrival
    rw [←line] at l
    rw [l] at e
    cases y : line (table P) (true::v) j with
    | nil =>
      rw [y] at e
      have := ((Queue.last ..).mp e).1
      contradiction
    | cons x s =>
      rw [y] at e
      obtain ⟨_,rfl⟩ := (Queue.step ..).mp e
      rw [Queue.ticks,l,(Queue.hardware ..).1]
      exact extendVisit g (by omega) (ih (by omega)) y

theorem lastVisit (b : Bank) (o : opening (table P) (true::v) k t)
    (e : line (table P) (true::v) k=[]) :
    let p := table P
    let w := true::v
    ring p (trace p w) b w.length (date p w k t+lag (interval p w.length k)) := by
  have i : 0<k := Empty.beforeEnd (j:=0) (by change true::v≠[];simp) e
  exact finishOff (commanded b o i) (duration ..) ((answer o i (every o i).2.1).mpr e)

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
