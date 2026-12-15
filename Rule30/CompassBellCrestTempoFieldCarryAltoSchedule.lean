import Rule30.CompassBellCrestTempoFieldCarryAltoClock

/-! Fixed stationary pulse words identify the starts and the positive second contacts at every tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)
open Fir (view)
open Lilt (pulse)


def armed (r : Nat → Row) (t : Nat) (p : Nat) := ∃a,lock r t a p
def shot (r : Nat → Row) (t : Nat) := armed r t 12 ∨ armed r t 3 ∨ armed r t 8
def high (r : Nat → Row) (t : Nat) := lock r t true 4
def stamp (n j : Nat) := origin n+14*(j/3)+5*(j%3)

variable {r : Nat → Row} {s : Bool} {n t p : Nat}

theorem Covered.armed (h : Covered r n s) (l : p<14) :
    armed r t p ↔ origin n≤t ∧ p=phase (t-Recur.anchor n) := by
  simp only [Alto.armed,h.lock l]
  exact ⟨fun ⟨_,u,_,q⟩ => ⟨u,q⟩,fun ⟨u,q⟩ => ⟨s,u,rfl,q⟩⟩

theorem Covered.shot (h : Covered r n s) (t : Nat) :
    shot r t ↔ ∃j,t=stamp n j := by
  rw [Alto.shot,h.armed (by decide),h.armed (by decide),h.armed (by decide)]
  constructor
  · let k := (t-origin n)/14
    rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩)
    · exact ⟨3*k,by unfold stamp k phase origin window period at *;omega⟩
    · exact ⟨3*k+1,by unfold stamp k phase origin window period at *;omega⟩
    exact ⟨3*k+2,by unfold stamp k phase origin window period at *;omega⟩
  rintro ⟨j,rfl⟩
  unfold stamp phase origin window period
  rcases show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega with e|e|e <;> rw [e] <;> omega

theorem Covered.high (h : Covered r n s) (t : Nat) :
    high r t ↔ s=true ∧ ∃k,t=stamp n (3*k+1)+1 := by
  rw [Alto.high,h.lock (by decide)]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨b.symm,(t-origin n)/14,by unfold stamp phase origin window period at *;omega⟩
  rintro ⟨b,k,rfl⟩
  unfold stamp phase origin window period
  exact ⟨by omega,b.symm,by omega⟩

theorem strict {i j : Nat} (l : i<j) : stamp n i<stamp n j := by
  unfold stamp;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
