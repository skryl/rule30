import Rule30.WatchHeadPilotPins

/-!
A single raw ray reads the thirteen alternatives in a fixed time
window. Each is a literal cell once per window. At an unmodified
strobe, ray 2 by itself tests residue zero. The following 24 ticks
provide the other twelve readings. A pulse is there at exactly one
of those thirteen samples.
-/
namespace Rule30.HeadPilot
open Ruler (frame add)
open Packet (evolve)

def delay (i : Nat) := 2*((10*i)%13)

theorem trace (t : Nat) :
    frame seed t 2=decide (t%2=0 ∨ t%26=1) ∧
    (t%2=1 → frame seed t 3=(!frame seed t 2)) := by
  have g : ∀ i : Fin 26,
      (evolve word i.val).testBit 2=decide (i.val%2=0 ∨ i.val=1) ∧
      (i.val%2=1 → (evolve word i.val).testBit 3=(!(evolve word i.val).testBit 2)) := by decide +kernel
  have p : frame seed t 2=(evolve word (t%26)).testBit 2 := upper t 2 (by decide)
  have r : frame seed t 3=(evolve word (t%26)).testBit 3 := upper t 3 (by decide)
  have z := g ⟨t%26,by omega⟩
  rw [p,r]
  simp only [show t%26%2=t%2 by omega] at z
  exact z

theorem serial (s i : Nat) (a : i<13) :
    frame (live s) (delay i) 2=decide (s%13=i) := by
  rw [live,←add,(trace _).1,Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
  have g : ∀ j k : Fin 13,
      (32*j.val+1+delay k.val)%26=1 ↔ j.val=k.val := by decide +kernel
  have h := g ⟨s%13,by omega⟩ ⟨i,a⟩
  dsimp only [delay] at h ⊢
  omega

theorem zero (s : Nat) : live s 2=decide (s%13=0) := by
  have h := serial s 0 (by decide)
  rwa [show delay 0=0 by decide,Ruler.origin] at h

theorem short (i : Nat) : delay i≤24 ∧ delay i<q.P := by
  rw [period];unfold delay;omega

theorem pulse (s : Nat) :
    frame (live s) (delay (s%13)) 2=true ∧
    ∀ i,i<13 → frame (live s) (delay i) 2=true → i=s%13 := by
  constructor
  · rw [serial _ _ (by omega),decide_eq_true rfl]
  intro i a h
  rw [serial _ _ a,decide_eq_true_iff] at h
  exact h.symm

theorem aligned (s i : Nat) (a : i<13) :
    frame (live s) (delay i) 2=held (live s) i := by
  rw [serial _ _ a,one _ _ a]

end Rule30.HeadPilot
