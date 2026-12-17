import Rule30.TrackLyricWestProbeGauge

/-! A live interface with no absolute tick, index, length, tape or
phase register. Its inputs are the current two raw cells. A sweep
updates the meter and one countdown selects visits. -/
namespace Rule30.TrackLyric.West.Probe
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1200

def tick (p : CTS.Program) (a : Meter) : Option Nat → Option Nat
  | none => none
  | some 0 => (delay p a).map Nat.pred
  | some (n+1) => some n

def clock (p : CTS.Program) (f : Nat → Pair) (s : Nat) : Nat → Option Nat
  | 0 => some 0
  | n+1 => tick p (meter f s n) (clock p f s n)
def ring (p : CTS.Program) (f : Nat → Pair) (s n : Nat) :=
  clock p f s n=some 0 ∧ clock p f s (n+1)=none

structure Reader where
  view : Meter
  wait : Option Nat
def beginAt (f : Nat → Pair) (s : Nat) : Reader := ⟨prepare f s,some 0⟩
def live (p : CTS.Program) (z : Pair) (r : Reader) : Reader :=
  ⟨push z r.view,tick p r.view r.wait⟩
def iterate (p : CTS.Program) (f : Nat → Pair) (s : Nat) : Nat → Reader
  | 0 => beginAt f s
  | n+1 => live p (f (s+n+1)) (iterate p f s n)

variable {p : CTS.Program} {w v : Word} {k s n d r j : Nat} {b : Bool}
  {f : Nat → Pair}

theorem online (p : CTS.Program) (f : Nat → Pair) (s n : Nat) :
    iterate p f s n=⟨meter f s n,clock p f s n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate,ih];rfl

theorem finish (g : clock p f s n=some 0) (e : delay p (meter f s n)=none) :
    ring p f s n := by
  refine ⟨g,?_⟩
  rw [clock,g,tick,e];rfl

theorem rest (g : clock p f s n=some d) : clock p f s (n+d)=some 0 := by
  induction d generalizing n with
  | zero => exact g
  | succ d ih =>
    have h : clock p f s (n+1)=some d := by rw [clock,g,tick]
    rw [show n+(d+1)=n+1+d by omega]
    exact ih h

theorem running (g : clock p f s n=some 0) (e : delay p (meter f s n)=some d)
    (l : 0<d) : clock p f s (n+d)=some 0 := by
  cases d with
  | zero => contradiction
  | succ d =>
    have h : clock p f s (n+1)=some d := by rw [clock,g,tick,e];rfl
    rw [show n+(d+1)=n+1+d by omega]
    exact rest h

theorem locked (g : clock p f s n=none) (a : n≤r) : clock p f s r=none := by
  induction a with
  | refl => exact g
  | step _ ih => rw [clock,ih,tick]

theorem later (g : clock p f s n=some 0) (r : ring p f s j) : n≤j := by
  apply Nat.le_of_not_gt
  intro a
  rw [locked r.2 a] at g
  contradiction

theorem single (e : ring p f s n) (h : ring p f s j) : n=j :=
  Nat.le_antisymm (later e.1 h) (later h.1 e)

def visit (p : CTS.Program) (w : Word) (s k : Nat) :=
  ∃n,k≤n+1 ∧ opening p w k (s+n) ∧ Empty.expanded p w k ∧
    clock p (trace p w) s n=some 0

theorem advance (l : extent p w≤s) (z : w≠[]) (u : visit p w s k)
    (e : line p w k=b::v) : visit p w s (k+1) := by
  obtain ⟨n,a,o,h,r⟩ := u
  have d := Nat.mul_pos (positive p) (Queue.crossed p (3*k) b v).1
  refine ⟨_,?_,?_,Nat.lt_of_lt_of_le h (lengthNext ..),running r (more l o h z e) d⟩
  · omega
  rw [←Nat.add_assoc]
  exact Clock.advance o e

theorem endAt (l : extent p w≤s) (u : visit p w s k) (e : line p w k=[]) :
    ∃n,opening p w k (s+n) ∧ ring p (trace p w) s n := by
  obtain ⟨n,_,o,_,r⟩ := u
  exact ⟨n,o,finish r (stop l o e)⟩

end Rule30.TrackLyric.West.Probe
