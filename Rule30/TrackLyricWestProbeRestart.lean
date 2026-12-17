import Rule30.TrackLyricWestProbeRenew

/-! Every genuine noninitial command is visited. The only samples
present at that visit are the ones since the preceding visit. -/
namespace Rule30.TrackLyric.West.Probe.Stretch
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 1500

def startDelay (p : CTS.Program) (N : Nat) := initial p N-beginTime p N
def station (p : CTS.Program) (f : Nat → Pair) (N u : Nat) :=
  live p f (beginTime p N) (startDelay p N) (u-beginTime p N)
def arrives (p : CTS.Program) (w : Word) (k t : Nat) :=
  let d := date p w k t
  let f := trace p w
  0<k ∧ large p w k ∧ beginTime p w.length≤d ∧ ∃s,wide p w s d ∧
    station p f w.length d=some (0,rawData f s (d-s))

variable {p : CTS.Program} {P v w : Word} {k t n s u r : Nat}
  {f : Nat → Pair} {a : Bool} {z : List Pair}

theorem firstVisit (l : large p w 1) (h : Empty.tailAt p w 1=w.length+12) :
    arrives p w 1 (Clock.boot p w.length) := by
  have e : date p w 1 (Clock.boot p w.length)=initial p w.length := by rw [date,h,initial]
  have y := firstWide p w
  dsimp only [arrives]
  rw [e]
  exact ⟨Nat.zero_lt_one,l,Nat.le_of_lt (pos y),_,y,
    startAt p (trace p w) (beginTime p w.length) (startDelay p w.length)⟩

theorem start (P v : Word) :
    arrives (table P) (true::v) 1 (Clock.boot (table P) (true::v).length) :=
  firstVisit (opensWide P v) (Roll.tail P v)

theorem resume (e : station p f n t=some (0,z)) (l : beginTime p n≤t)
    (h : reply p z=some r) (a : t<u) (b : t+r=u) :
    station p f n u=some (0,rawData f t (u-t)) := by
  unfold station at e ⊢
  rw [show u-beginTime p n=t-beginTime p n+r by omega,show u-t=r by omega]
  simpa only [Nat.add_sub_of_le l] using (repeatAt e h (by omega))

theorem contact (o : opening p w k t) (g : arrives p w k t) (b : w≠[])
    (e : line p w k=a::v) :
    let r := t+period p*Queue.cost p (3*k) a v
    let d := date p w k t
    let y := date p w (k+1) r
    station p (trace p w) w.length y=some (0,rawData (trace p w) d (y-d)) := by
  obtain ⟨i,l,z,s,m,h⟩ := g
  have j := pos m
  have a := measuredRank o i l m (show date p w k t=s+(date p w k t-s) by omega)
  have u := reading a
  rw [e,List.head?_cons] at u
  apply resume h z _ (pos (laterWide o l _)) (lengthened e b l a)
  rw [reply,u]
  rfl

theorem step (o : opening p w k t) (g : arrives p w k t) (b : w≠[])
    (e : line p w k=a::v) :
    arrives p w (k+1) (t+period p*Queue.cost p (3*k) a v) := by
  have y := laterWide o g.2.1 (t+period p*Queue.cost p (3*k) a v)
  exact ⟨Nat.succ_pos _,grown g.2.1,Nat.le_trans g.2.2.1 (Nat.le_of_lt (pos y)),
    _,y,contact o g b e⟩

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

end Rule30.TrackLyric.West.Probe.Stretch
