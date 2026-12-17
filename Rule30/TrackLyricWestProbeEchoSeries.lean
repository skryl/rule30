import Rule30.TrackLyricWestProbeEchoRoom

/-! A feedback protocol which stores no block of input bits at the
port. A countdown opens a fresh capture when it reaches the cue.
The line returns a positive report or one delay to be counted from
the return. Round labels are proof coordinates, not clock inputs. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Shape (table)
open Stretch (high)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1550

structure Round where
  last : Nat
  size : Nat
def ask (s q : Nat) : Round := ⟨s+q,window q⟩
def origin (p : CTS.Program) (N : Nat) := ask (beginTime p N) (startDelay p N)
def yes (f : Nat → Pair) (r : Round) := alarmAt f r.last r.size
def delay (p : CTS.Program) (f : Nat → Pair) (r : Round) :=
  let g := feed f r.last r.size
  let t := r.size+lag r.size
  wait p (save g r.size t/2)-age g r.size t
def resume (p : CTS.Program) (f : Nat → Pair) (r : Round) :=
  ask (r.last+lag r.size) (delay p f r)
inductive Reach (p : CTS.Program) (f : Nat → Pair) (N : Nat) : Round → Prop
  | first : Reach p f N (origin p N)
  | more {r} (a : Reach p f N r) (e : yes f r=false) : Reach p f N (resume p f r)

def target (p : CTS.Program) (w : Word) (k t : Nat) : Round :=
  ⟨date p w k t,interval p w.length k⟩
def ready (p : CTS.Program) (w : Word) (k t : Nat) :=
  Reach p (trace p w) w.length (target p w k t)

variable {p : CTS.Program} {P w v u : Word} {k t d : Nat} {a : Bool} {r : Round}

theorem answer (o : opening p w k t) (i : 0<k) (l : large p w k) :
    yes (trace p w) (target p w k t)=true ↔ line p w k=[] := (physical o i l).2.2

theorem initial (o : opening p w 1 (Clock.boot p w.length)) :
    origin p w.length=target p w 1 (Clock.boot p w.length) := by
  obtain ⟨u,e⟩ := boot o rfl
  have y := (cue e).1
  have a : beginTime p w.length≤firstDate p w.length := Nat.le_of_lt u
  rw [origin,ask,y,startDelay,Nat.add_sub_of_le a]
  rfl

theorem freshWait (o : opening p w k t) (i : 0<k) (l : large p w k) :
    delay p (trace p w) (target p w k t)=
      wait p (high (observed p w k t))-lag (interval p w.length k) := by
  have z := (physical o i l).1
  dsimp only [delay,target]
  rw [elapsed _ (duration p w.length k)]
  unfold depthAt reading at z
  rw [z]

private theorem advanceRound {p : CTS.Program} {f : Nat → Pair} {x y : Round} {d : Nat}
    (l : lag x.size<d) (a : x.last+d=y.last)
    (b : delay p f x=d-lag x.size) (c : window (d-lag x.size)=y.size) :
    resume p f x=y := by
  rw [resume,ask,b,c,show x.last+lag x.size+(d-lag x.size)=y.last by omega]

private theorem keep {z : Bool} {v y : Word} {a : Bool} (b : z=true ↔ v=[]) (e : v=a::y) :
    z=false := Bool.eq_false_iff.mpr (by rw [Ne,b,e];simp)

theorem continues (o : opening (table P) (true::v) k t) (i : 0<k)
    (e : line (table P) (true::v) k=a::u) :
    let p := table P
    let w := true::v
    let r := target p w k t
    yes (trace p w) r=false ∧
    resume p (trace p w) r=target p w (k+1) (t+period p*Queue.cost p (3*k) a u) := by
  have l := (every o i).2.1
  have h := (advance o i l (by simp) e).2
  obtain ⟨b,c,_⟩ := slack o i (Clock.advance o e) h
  exact ⟨keep (answer o i l) e,
    advanceRound (x:=target (table P) (true::v) k t)
      (y:=target (table P) (true::v) (k+1) (t+period (table P)*Queue.cost (table P) (3*k) a u))
      b h (freshWait o i l) (cue c).1⟩

theorem nextVisit (o : opening (table P) (true::v) k t) (i : 0<k)
    (g : ready (table P) (true::v) k t) (e : line (table P) (true::v) k=a::u) :
    ready (table P) (true::v) (k+1) (t+period (table P)*Queue.cost (table P) (3*k) a u) := by
  obtain ⟨m,h⟩ := continues o i e
  unfold ready
  rw [←h]
  exact Reach.more g m

theorem allVisits (o : opening (table P) (true::v) k t) (i : 0<k) :
    ready (table P) (true::v) k t := by
  unfold opening at o
  induction o with
  | start => contradiction
  | @next j r d g e ih =>
    by_cases z : j=0
    · subst j
      have m := (Clock.start P v).1
      have h := Contact.Open.unique (Contact.Open.next g e) m
      rw [h,ready,←initial m]
      exact Reach.first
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
      exact nextVisit g (by omega) (ih (by omega)) b

theorem onlyVisits (h : Reach (table P) (trace (table P) (true::v)) (true::v).length r) :
    ∃k t,0<k ∧ opening (table P) (true::v) k t ∧ r=target (table P) (true::v) k t := by
  induction h with
  | first =>
    have m := (Clock.start P v).1
    exact ⟨1,_,by decide,m,initial m⟩
  | more _ e ih =>
    obtain ⟨k,t,i,o,rfl⟩ := ih
    cases b : line (table P) (true::v) k with
    | nil =>
      rw [(answer o i (every o i).2.1).mpr b] at e
      contradiction
    | cons a u =>
      exact ⟨_,_,Nat.succ_pos k,Clock.advance o b,(continues o i b).2⟩

end Rule30.TrackLyric.West.Probe.Sync.Relay
