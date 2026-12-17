import Rule30.TrackLyricWestProbeRoll

/-! Every genuine opening after the first write is a visit with
exactly the finite data specified by the current end address. -/
namespace Rule30.TrackLyric.West.Probe.Roll
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

def arrives (p : CTS.Program) (w : Word) (k t : Nat) :=
  let s := Clock.boot p w.length
  let f := trace p w
  large p w k ∧ ∃j,t=s+j ∧
    walker p f s (w.length+12) j=some (full p f t (Empty.tailAt p w k))

variable {P v : Word} {k t : Nat}

theorem tail (P v : Word) :
    Empty.tailAt (table P) (true::v) 1=(true::v).length+12 := by
  rw [show 1=0+1 from rfl,advanceTail (v:=v) (a:=true) rfl]
  rw [Empty.tailAt,Nat.zero_add]
  rfl

theorem firstVisit {p : CTS.Program} {w : Word} (g : large p w 1)
    (l : Empty.tailAt p w 1=w.length+12) :
    arrives p w 1 (Clock.boot p w.length) := by
  refine ⟨g,0,Nat.add_zero _ |>.symm,?_⟩
  rw [walker,l]

theorem start (P v : Word) :
    arrives (table P) (true::v) 1 (Clock.boot (table P) (true::v).length) := by
  exact firstVisit (opensWide P v) (tail P v)

theorem step (o : opening (table P) (true::v) k t) (h : arrives (table P) (true::v) k t)
    {a : Bool} {u : Word} (e : line (table P) (true::v) k=a::u) :
    arrives (table P) (true::v) (k+1) (t+period (table P)*Queue.cost (table P) (3*k) a u) := by
  obtain ⟨l,j,rfl,r⟩ := h
  have b := changeWord o l (by simp) e
  have g := Nat.mul_pos (positive (table P)) (Queue.crossed (table P) (3*k) a u).1
  have y := nextAt r (Nat.le_of_lt (inside o l).1) b (Nat.le_of_lt (advances P e)) g
  refine ⟨grown l,_,Nat.add_assoc ..,?_⟩
  rw [Nat.add_assoc]
  exact y

theorem every (o : opening (table P) (true::v) k t) (pos : 0<k) :
    arrives (table P) (true::v) k t := by
  unfold opening at o
  induction o with
  | start => contradiction
  | @next j r d g e ih =>
    by_cases z : j=0
    · subst j
      have h := Contact.Open.unique (Contact.Open.next g e) (Clock.start P v).1
      rw [h];exact start P v
    have a := g.arrival
    rw [←line] at a
    rw [a] at e
    cases b : line (table P) (true::v) j with
    | nil =>
      rw [b] at e
      have := ((Queue.last ..).mp e).1
      contradiction
    | cons x y =>
      rw [b] at e
      obtain ⟨_,rfl⟩ := (Queue.step ..).mp e
      rw [Queue.ticks,a,(Queue.hardware ..).1]
      exact step g (ih (by omega)) b

theorem data (o : opening (table P) (true::v) k t) (l : 0<k) :
    let p := table P
    let w := true::v
    let n := Empty.tailAt p w k
    receive p n (slice p (trace p w) t n)=(line p w k).head? :=
  headAt o (every o l).1

end Rule30.TrackLyric.West.Probe.Roll
