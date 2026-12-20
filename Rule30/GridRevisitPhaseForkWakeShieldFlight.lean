import Rule30.GridRevisitPhaseForkWakeShieldCheck

/-!
Check every moment until the left edge of the READ detector crosses
the lower boundary of the receiver. At nominal time the first cell
is 2,635 rays inside the common plate. A late signal can cross only
a subset of those rays before this part of the proof ends.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
open HiddenFollow.Phase HiddenTile
open Ruler (frame)
open LampStop.Borrow.Toggle (Probe.marker)
open LampStop.Borrow.Toggle
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option exponentiation.threshold 4096

open LampStop.Octave.Half
open Subtract.Delay.Hold.Dense (pivot)

structure Ready (x : Row) (j : Int) (p t : Nat) : Prop where
  high : Plate x j p false
  low : Strip x (j-3261-272) 272 (Table.layer (Table.back (t+2438)))

def delay (t k : Nat) (c : Bool) := t+34*(8*k)+lag c

variable {x y : Row} {j i : Int} {p t u n m k s : Nat} {c : Bool}

theorem Ready.base (q : Ready x j p t) (g : Fetch.Signal x j p (t+34*(8*k)) c)
    (l : s≤delay t k c) :
    Strip (frame x s) (j-3261-272) 272 (Table.layer (Table.back (t+2438)+s)) := by
  let b := Table.back (t+2438)
  have e := g.phase
  have v : Band.Idle (fun r => Table.drive (b+r)) x (j-3261) s := by
    intro i h
    exact (q.high.quiet (t:=delay t k c) g.1 i (by omega)).rephase (q:=18+(b+i))
      (by rw [show shift false=10 from rfl];unfold b Table.back;omega)
  have step (i : Nat) :
      Table.layer (b+i)<2^272 ∧ eff (Table.layer (b+i))=Table.clock (b+i) ∧
      ∀z : Fin 4,eff z.val=Table.drive (b+i) →
      tick (2^272*z.val+Table.layer (b+i))%2^272=Table.layer (b+(i+1)) := by
    rw [←Nat.add_assoc]
    exact Table.stable _
  exact (Band.idle (vAt:=fun i => Table.layer (b+i)) (by decide) step q.low v).1

theorem Ready.still (q : Ready x j p t) (g : Fetch.Signal x j p (t+34*(8*k)) c)
    (l : s≤delay t k c) :
    Strip (frame x s) (pivot j) 3533 (cold ((Table.back (t+2438)+s)%68)) := by
  let b := Table.back (t+2438)+s
  have r : Strip (frame x s) (j-3261) 3261 (slab false (8+b%68)) :=
    (q.high.wait (t:=s) (fun r e => g.1 r (by unfold delay at l;omega))).rephase
      (by have := g.phase;unfold b Table.back;omega)
  have z := q.base g l
  rw [cold,show Table.layer (b%68)=Table.layer b by rw [Table.layer,Table.layer,Nat.mod_mod]]
  exact Pace.join z r (Table.stable _).1

theorem Ready.loaded (q : Ready x j p t) (g : Fetch.Signal x j p (t+34*(8*k)) c) :
    Strip (frame x (delay t k c)) (pivot j) (3533+(out c).width) (inbound c) := by
  have r : Strip (frame x (delay t k c)) (j-3261) 3261 (slab false (out c).phase) :=
    (q.high.wait g.1).rephase (by have := g.2.2;omega)
  have w : Strip (frame x (delay t k c)) (j-3261) (3261+(out c).width) (seed c) :=
    Pace.join r g.2.1 (parts false _).1
  have z := q.base g (Nat.le_refl _)
  rw [Table.layer,show (Table.back (t+2438)+delay t k c)%68=(10+lag c)%68 by
    unfold delay Table.back;omega,←Table.layer] at z
  rw [show 3533+(out c).width=272+(3261+(out c).width) by omega]
  exact Pace.join z w (Table.stable _).1

theorem Ready.clear (q : Ready x j p t) (g : Fetch.Signal x j p (t+34*(8*k)) c)
    (a : t≤s) (l : s≤t+2635) (e : i=j+↑t-898-↑s) :
    ¬Match (frame x s) i := by
  let u := t+2635-s
  have ui : i=pivot j+↑u := by unfold pivot u;omega
  by_cases b : s<delay t k c
  · intro m
    have f := window (q.still g (Nat.le_of_lt b)) (by omega) (by unfold u at ui;omega) m
    rw [show (i-pivot j).toNat=u by omega] at f
    exact excludes (idleCheck ⟨_,by omega⟩) (i:=u) (by unfold u;omega) f
  let r := s-delay t k c
  have v := q.loaded g
  have lim : lag c≤12 := by cases c <;> decide
  by_cases d : r<2438-lag c
  · have y := sevenAt v (clockCheck c) (Nat.le_of_lt d)
    have z := avoids (k:=k) (u:=u) y (approachCheck c) d (by unfold u r delay;unfold delay at b;omega)
    rwa [←Ruler.add,show delay t k c+r=s by unfold r;omega,←ui] at z
  have w := (Seven.begin (show Packet.Has (Fir.view (frame x (delay t k c)) (pivot j)) 0
      (3533+(out c).width) (inbound c) from by
        intro f m
        rw [Fir.view,Int.zero_add]
        exact (v _ m).symm)).advance (clockCheck c)
  have h : Strip (frame (frame x (delay t k c)) (2438-lag c)) (pivot j)
      (272+room c) (outgoing c) := by
    intro f m
    have h := w.1 f m
    rw [Tap.plane,Int.zero_add] at h
    exact h.symm
  let m := s-(t+34*(8*k)+2438)
  have f : m<198 := by unfold r delay at d;unfold m;omega
  have y := sixAt h (exitCheck c) (r:=m) (by omega)
  have z := avoids (k:=k) (u:=u) y (deliveryCheck c) f
    (by unfold r delay at d;unfold u m;omega)
  rwa [←Ruler.add,←Ruler.add,show delay t k c+(2438-lag c+m)=s by
    unfold r delay at d;unfold m delay;omega,←ui] at z

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
