import Rule30.DoubleRelayBobbinTrackPostReaderChordClock

/-! At the same sparse dates for every assignment, read a fixed raw site. Every job occurs infinitely often on one common western tape. A dedicated tape can instead use all sufficiently late rounds. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Reader
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy hiding gap
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace Chord
open Dovetail (Tile Service)
open Resume (Record)
open Jobs (Job payload service accepts)

theorem signal (c : Cast) (n m : Nat) (l : m≤n) :
    let a := c.choose n
    let x := c.row a
    let d := c.stamp n
    let t := probe n m
    run x t 15=heads Penta.Pulse.source (payload a) (command n) ∧
    run x t 15=run x d.date d.site ∧
    run (d.edit x d.site) (t-d.date) 15=(!run x t 15) ∧
    run (d.edit x (d.site-2)) (t-d.date) 15=false := by
  have u : m≤round n := by have := room n;omega
  have h := c.delivered n
  dsimp only [probe]
  rw [h.heads _ u,h.launch,h.edited _ u,h.disabled _ u]
  simp

theorem sameTime (f : Nat → Job) (n m : Nat) (l : m≤n)
    (a : Job) (q : f n=a) (r : (payload a).length≤n) :
    run ((assign f).row a) (probe n m) 15=heads Penta.Pulse.source (payload a) (command n) := by
  have z := (signal (assign f) n m l).1
  have k : (assign f).choose n=a := (selected f n (by rw [q];exact r)).trans q
  exact Eq.mp (congrArg (fun u => run ((assign f).row u) (probe n m) 15=
    heads Penta.Pulse.source (payload u) (command n)) k) z

def dedicated (a : Job) := assign (fun _ => a)
def pool := assign Jobs.visit

theorem constant (a : Job) (h : ¬accepts a) (j : Nat) :
    heads Penta.Pulse.source (payload a) (Penta.Pulse.tick j)=false := by
  apply Bool.eq_false_iff.mpr
  intro b
  exact h ((Jobs.reports a).mp ⟨j,b⟩)

theorem dedicatedAt (a : Job) (n m : Nat) (l : m≤n) (r : (payload a).length≤n) :
    run ((dedicated a).row a) (probe n m) 15 =
    heads Penta.Pulse.source (payload a) (command n) :=
  sameTime (fun _=>a) n m l a rfl r

theorem dedicatedLimit (a : Job) (b : Bool) (e : b=true ↔ accepts a) :
    ∃k,∀n≥k,∀m≤n,run ((dedicated a).row a) (probe n m) 15=b := by
  cases b with
  | false =>
    refine ⟨(payload a).length,fun n l m u => (dedicatedAt a n m u l).trans ?_⟩
    exact constant a (fun h=>Bool.false_ne_true (e.mpr h)) _
  | true =>
    obtain ⟨k,g⟩ := Jobs.permanent a (e.mp rfl)
    refine ⟨(payload a).length+k,fun n l m u => (dedicatedAt a n m u (by omega)).trans ?_⟩
    exact g (slot n) (by have := room n;omega)

def stage (a : Job) (k : Nat) := Jobs.trial a ((payload a).length+k)
def result (a : Job) (k m : Nat) := run (pool.row a) (probe (stage a k) m) 15

theorem capacityAt (a : Job) (k : Nat) : (payload a).length+k<stage a k :=
  Jobs.beyond a _

theorem assigned (a : Job) (k : Nat) : pool.choose (stage a k)=a := by
  have e : Jobs.visit (stage a k)=a := Jobs.occurs _ _
  have u := capacityAt a k
  exact (selected _ _ (by rw [e];omega)).trans e

theorem raw (a : Job) (k m : Nat) (u : m≤stage a k) :
    result a k m=heads Penta.Pulse.source (payload a) (command (stage a k)) :=
  sameTime Jobs.visit _ m u a (Jobs.occurs _ _) (by have := capacityAt a k;omega)

theorem silent (a : Job) (h : ¬accepts a) (k m : Nat) (u : m≤stage a k) :
    result a k m=false := (raw a k m u).trans (constant a h _)

theorem sustained (a : Job) (h : accepts a) :
    ∃k,∀i≥k,∀m≤stage a i,result a i m=true := by
  obtain ⟨k,g⟩ := Jobs.permanent a h
  refine ⟨k,fun i l m u => (raw a i m u).trans ?_⟩
  exact g (slot (stage a i)) (by have := capacityAt a i;have := room (stage a i);omega)

theorem universal (a : Job) (keep : Nat → Prop) (late : ∀k,∃i≥k,keep i)
    (pick : Nat → Nat) (l : ∀i,pick i≤stage a i) (cut : Nat) :
    (∃i,keep i ∧ cut≤probe (stage a i) (pick i) ∧ result a i (pick i)=true) ↔ accepts a := by
  constructor
  · rintro ⟨i,_,_,b⟩
    exact (Jobs.reports a).mp ⟨slot (stage a i),(raw a i _ (l i)).symm.trans b⟩
  intro h
  obtain ⟨k,z⟩ := sustained a h
  obtain ⟨i,q,r⟩ := late (k+cut)
  have := capacityAt a i
  have := inside (stage a i) (pick i) (l i)
  exact ⟨i,r,by omega,z i (by omega) _ (l i)⟩

end Chord

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
