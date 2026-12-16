import Rule30.CompassBellApertureSevenSoundPortRivetPinLaunch
import Rule30.CompassBellApertureSevenSoundPortRivetReefSource
import Rule30.CompassBellApertureSevenSoundPortRivetReefBand

/-! A pin may be armed at any nonnegative time. The phase-eight
field recovered after the read guarantees the fixed clock at
site zero has been ticking from the very first row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Pin

def epoch (t : Nat) := t+34
def hops (t n : Nat) := epoch t+13*(n+1)
def base (t n : Nat) : Int := 41*↑(hops t n)
def site (t n : Nat) := base t n+34
def laps (t n : Nat) := 10*epoch t+129*(n+1)
def first (t n : Nat) := 13*laps t n+4
def Prepared (x : Row) (t n : Nat) := Ready (run x t) (base t n)

variable {x : Row} {t n i : Nat}

theorem travel (t n : Nat) : t+(37+129*hops t n)=13*laps t n+3 := by
  unfold hops laps epoch;omega

theorem Prepared.field (h : Prepared x t n) : Lower (run x (epoch t)) (base t n) 8 := by
  rw [epoch,run_add];exact Ready.field h

theorem Prepared.initial (h : Prepared x t n) : Lower x (533*↑(n+1:Nat)) 8 := by
  have a := Latch.west h.field
  rwa [show base t n-41*↑(epoch t)=533*↑(n+1:Nat) by unfold base hops;omega] at a

theorem Prepared.fresh (h : Prepared x t n) : Reef.Fresh x := by
  have a := Fork.westward h.initial (13*(n+1)-1)
  rw [show (533:Int)*↑(n+1:Nat)-41*↑(13*(n+1)-1:Nat)=41 by omega] at a
  exact Reef.normal (a.phase (by omega))

theorem Prepared.early (h : Prepared x t n) (l : i≤epoch t) : ¬hit (run x i) 0 := by
  have a := h.field
  rw [show epoch t=i+(epoch t-i) by omega,run_add] at a
  have q := (Latch.west a).far (i+13*(n+1)-1)
  rwa [show base t n-41*↑(epoch t-i:Nat)-41*↑(i+13*(n+1)-1+1:Nat)=0 by
    unfold base hops;omega] at q

theorem Prepared.arrival (h : Prepared x t n) (v : run x t (site t n)=true) :
    Canal.First x 0 (13*laps t n+3) ∧ Pulse (run x (13*laps t n+3)) 0 := by
  have a := Ready.signal h v (hops t n)
  rw [show base t n-41*↑(hops t n)=0 by rw [base,Int.sub_self],←run_add,travel] at a
  refine ⟨⟨a.1.now,?_⟩,a.1⟩
  intro i p
  by_cases l : i≤epoch t
  · exact h.early l
  have z := travel t n
  unfold epoch at l
  rw [show i=t+(i-t) by omega,run_add]
  exact a.2 _ (by omega) (by omega)

theorem Prepared.on (h : Prepared x t n) (v : run x t (site t n)=true) :
    Reef.Loss x (laps t n) :=
  h.fresh.toReady.loss (h.fresh.toReady.receives.mp (h.arrival v).1)

theorem Prepared.off (h : Prepared x t n) (v : run x t (site t n)=false) :
    Reef.Quiet x ∧ Reef.Steady x := by
  apply Reef.quietOf h.fresh.toReady
  intro i
  by_cases l : i≤epoch t
  · exact h.early l
  unfold epoch at l
  have a := Ready.silent h v (hops t n) (i-t) (by omega)
  rwa [show base t n-41*↑(hops t n)=0 by rw [base,Int.sub_self],←run_add,
    show t+(i-t)=i by omega] at a

end Pin

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
