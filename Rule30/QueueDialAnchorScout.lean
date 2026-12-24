import Rule30.QueueDialAnchorRelay
import Rule30.QueueDialAnchorStart

/-! The scout starts at the left endpoint and moves west at half
speed. On even ticks it forwards the local comparison result, if
present. The gap is a geometric parameter in these formulas. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
open Pulse (Word)
open Gong (release)
open Ruler (frame)
open Ripple (Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

variable (x : Row) (m : Nat)

def packet (a : Nat) := wire x a (2*(2*m+3*a+1))

theorem geometry (a : Nat) :
    let t := 2*m+4*a
    let k := 2*m+3*a
    sample x a (2*k)=run x t (-↑m-↑(Orbit.west t)) ∧
    sample x a (2*k+1)=run x t (-↑m-↑(Orbit.west t)-1) := by
  intro t k
  rw [sample,sample,(westbound a k).1,(westbound a k).2]
  unfold t k Orbit.west
  constructor <;> congr 1 <;> omega

def meets (t z a : Nat) :=
  t%2=0 ∧ z=Orbit.west t ∧ t=m+2*a+z

theorem crosses (t z a : Nat) : meets m t z a ↔ t=2*m+4*a ∧ z=m+2*a := by
  unfold meets Orbit.west;omega

def send (t z : Nat) : Light :=
  let a := (t/2-m)/2
  if t%2=0 ∧ z=Orbit.west t ∧ t=m+2*a+z then wire x a (2*(t-a+1)) else none

theorem sent (t z y : Nat) :
    send x m t z=some y ↔ ∃a,meets m t z a ∧ packet x m a=some y := by
  dsimp only [send]
  constructor
  · split
    · next h =>
      intro g
      have e := (crosses m t z ((t/2-m)/2)).mp h
      exact ⟨_,h,by rw [packet,show 2*m+3*((t/2-m)/2)=t-(t/2-m)/2 by omega];exact g⟩
    intro h;contradiction
  rintro ⟨a,g,h⟩
  have l := (crosses ..).mp g
  unfold meets at g
  rw [show (t/2-m)/2=a by omega,if_pos g,show t-a=2*m+3*a by omega]
  exact h

variable (w : Word)

theorem ready (a i k : Nat) (g : a=2^i*(2*k+1)) :
    packet (seed w) (span w) a=Sieve.bit (some (i%3)) := by
  have h := upper w i
  have l : 2^i≤a := by rw [g];exact Nat.le_mul_of_pos_right _ (by omega)
  exact carried w a i k _ g (by omega)

theorem contact (a : Nat) :
    packet (seed w) (span w) a=Sieve.feed (6*a) := by
  have g : Sieve.feed (6*a)=Sieve.bit (Ripple.shade a) := by
    rw [Sieve.feed,Sieve.wire,Ripple.input,
      show 6*a=0+6*a by omega,Kite.receiver,Ripple.readout];rfl
  rw [g]
  by_cases e : a=0
  · subst a;rw [packet,dark,Ripple.silent];rfl
  obtain ⟨i,k,h⟩ := Ruler.decompose a (by omega)
  rw [ready _ _ _ _ h,Ripple.light a i k h]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
