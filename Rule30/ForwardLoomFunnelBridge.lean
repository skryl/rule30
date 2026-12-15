import Rule30.ForwardLoomFunnelClock

/-! Mount any selected contact of the fixed period-208 model.
Earlier evolution of the installed row preserves the positions
of all higher taps, the table, and all subsequent moving rows. -/
namespace Rule30.ForwardLoom.Funnel
open Rotor.Front.Pair.Compass.Queue
open Ruler (frame)
open Fast (Clock)
open Tower.Sentry.Canal (Lower)
open Watched.Control.Seven.Edge.Sound (Break Rings)

structure Bridge where
  horizon : Nat
  address : Nat
  phase : Nat

namespace Bridge
variable (s : Bridge)

def ticks := cadence*s.horizon
def displacement := ref.tap s.address-line s.ticks
def upper (i : Int) := ref.row s.phase (i+s.displacement)
def hub := mount s.upper s.ticks
def initial (k : Nat) := run s.hub (cadence*k)
def offset (k : Nat) := s.displacement-↑(cadence*k:Nat)
def edge (k : Nat) := ref.d-s.offset k
def pin (k : Nat) := line s.ticks+↑(cadence*k:Nat)
def pivot := level s.ticks+33

theorem gate : Gate (run s.hub s.ticks) (level s.ticks) := reached _ _

theorem shift (t : Nat) (i : Int) :
    run s.upper t i=run (ref.row s.phase) t (i+s.displacement) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem front (t : Nat) (i : Int) (l : line s.ticks≤i) :
    frame s.hub t i=frame (ref.row s.phase) t (i+s.displacement) := by
  rw [hub,Ruler.same (retained s.upper s.ticks) t i l,frame,frame,s.shift]
  congr 1
  omega

theorem received :
    run s.hub s.ticks s.pivot=ref.row (s.phase+s.horizon) (ref.tap s.address) := by
  have e := s.front s.ticks (line s.ticks) (Int.le_refl _)
  rw [frame,show line s.ticks+↑s.ticks=s.pivot by unfold line pivot;omega,
    show line s.ticks+s.displacement=ref.tap s.address by unfold displacement;omega] at e
  rw [ref.add]
  exact e

theorem after (k t : Nat) (i : Int) (l : s.pin k≤i) :
    frame (s.initial k) t i=frame (ref.row (s.phase+k)) t (i+s.offset k) := by
  have e : line s.ticks≤i-↑(cadence*k:Nat) := by unfold pin at l;omega
  have h := s.front (cadence*k+t) _ e
  rw [frame,show i-↑(cadence*k:Nat)+↑(cadence*k+t:Nat)=i+↑t by omega,
    show i-↑(cadence*k:Nat)+s.displacement=i+s.offset k by unfold offset;omega,
    run_add,Ruler.add] at h
  rw [ref.add]
  exact h

theorem upperEq (k : Nat) (i : Int) (l : s.pin k≤i) :
    s.initial k i=ref.row (s.phase+k) (i+s.offset k) := by
  have q := s.after k 0 i l
  rwa [Ruler.origin,Ruler.origin] at q

theorem room (k : Nat) : s.pin k≤s.edge k := by
  unfold pin edge offset displacement Clock.tap
  omega

theorem restored {k : Nat} (l : k≤s.horizon) : Lower (s.initial k) 0 0 := by
  have h := reset s.gate
  have a : cadence*k≤s.ticks := Nat.mul_le_mul_left _ l
  rw [show s.ticks=cadence*k+(s.ticks-cadence*k) by omega,run_add] at h
  have z : Lower (s.initial k) (Tower.Sentry.Canal.site (cadence*k)) 0 :=
    Tower.Sentry.Canal.Latch.initial (t:=s.ticks-cadence*k) (n:=cadence*k)
      (by rw [show Tower.Sentry.Canal.Latch.origin (s.ticks-cadence*k) (cadence*k)=
        Tower.Sentry.Canal.Latch.origin (cadence*k+(s.ticks-cadence*k)) 0 by
        unfold Tower.Sentry.Canal.Latch.origin Tower.Sentry.Canal.Latch.distance Tower.Sentry.Canal.site;omega];exact h)
  have west (i : Nat) : Lower (s.initial k)
      (Tower.Sentry.Canal.site (cadence*k)-41*↑i) i := by
    induction i with
    | zero => simpa using z
    | succ i ih =>
      rw [show Tower.Sentry.Canal.site (cadence*k)-41*↑(i+1:Nat)=
        Tower.Sentry.Canal.site (cadence*k)-41*↑i-41 by omega]
      exact ih.west
  have w := west (cadence*k)
  rw [show Tower.Sentry.Canal.site (cadence*k)-41*↑(cadence*k:Nat)=0 by
    unfold Tower.Sentry.Canal.site;omega] at w
  exact w.phase (by unfold cadence;omega)

end Bridge
end Rule30.ForwardLoom.Funnel
