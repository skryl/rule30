import Rule30.TrackLyricWestProbeLanding

/-! The single-register controller meets every required reset and
gets a complete measurement before the next countdown cue. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ferry
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Shape (table)
open Stretch (high)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1600

def activeRound (b : Chain) (p : CTS.Program) (w : Word) (r : Round) :=
  enter p (trace p w) b w.length r.last r.size

variable {p : CTS.Program} {P v w u : Word} {k t : Nat} {r : Round} {b : Chain} {a : Bool}

theorem initialRound (b : Chain) (o : opening p w 1 (Clock.boot p w.length)) :
    activeRound b p w (Relay.origin p w.length) := by
  obtain ⟨l,h⟩ := boot o rfl
  have e := cue (first (trace p w) b (Nat.le_refl (beginTime p w.length))) (Nat.le_refl _) h
  rw [activeRound,Relay.origin,ask]
  dsimp only
  rw [(Relay.cue h).1]
  exact e

private theorem nextRound {p : CTS.Program} {f : Nat → Pair} {H D T U N h : Nat}
    (m : enter p f b N T D) (z : 0<D) (e : ∀i,test (feed f T D) D i=false)
    (x : 2*D<3*H) (w : H=top (record (feed f T D) (D-1)) (D-1))
    (l : T+wait p H=U) (a : 3*H<wait p H) (g : fit (wait p H-3*H) h) :
    enter p f b N U (3*2^h) := by
  obtain ⟨v,r⟩ := lastReply m z e x w
  have := m.1
  have y := cue r (by omega) g
  rw [show T+3*H+(wait p H-3*H)=U by omega] at y
  exact y

theorem pass (o : opening (table P) (true::v) k t)
    (i : 0<k) (g : activeRound b (table P) (true::v) (target (table P) (true::v) k t))
    (e : line (table P) (true::v) k=a::u) :
    let p := table P
    let w := true::v
    activeRound b p w (target p w (k+1) (t+period p*Queue.cost p (3*k) a u)) := by
  have l := (every o i).2.1
  have h := (Sync.advance o i l (by simp) e).2
  obtain ⟨d,m⟩ := height o i l
  obtain ⟨y,c⟩ := room o i (Clock.advance o e) h m
  have z := duration (table P) (true::v).length k
  have q := (physical o i l).2.1
  exact nextRound g z (fun j => Bool.eq_false_iff.mpr (fun a => by
    have := ((q j).mp a).2;rw [e] at this;contradiction)) d (recordAt _ _ z) h y c

theorem tracked (b : Chain)
    (h : Reach (table P) (trace (table P) (true::v)) (true::v).length r) :
    activeRound b (table P) (true::v) r := by
  induction h with
  | first => exact initialRound b (Clock.start P v).1
  | more p e ih =>
    obtain ⟨k,t,i,o,rfl⟩ := onlyVisits p
    cases g : line (table P) (true::v) k with
    | nil =>
      rw [(answer o i (every o i).2.1).mpr g] at e
      contradiction
    | cons a u =>
      rw [(continues o i g).2]
      exact pass o i ih g

theorem commanded (b : Chain) (o : opening (table P) (true::v) k t) (i : 0<k) :
    let p := table P
    let w := true::v
    enter p (trace p w) b w.length (date p w k t) (interval p w.length k) :=
  tracked b (allVisits o i)

theorem lastVisit (b : Chain) (o : opening (table P) (true::v) k t)
    (e : line (table P) (true::v) k=[]) :
    let p := table P
    let w := true::v
    ring p (trace p w) b w.length (date p w k t+lag (interval p w.length k)) := by
  have i : 0<k := Empty.beforeEnd (j:=0) (by change true::v≠[];simp) e
  have h := (physical o i (every o i).2.1).2.1
  exact firstReply (commanded b o i) (duration ..) (fun j => (h j).trans
    ⟨fun a => a.1,fun a => ⟨a,e⟩⟩)

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ferry
