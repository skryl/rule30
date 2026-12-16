import Rule30.CouplerAdjacentTable

/-! A two-input packet sender whose contact sites are consecutive.
All cells beyond site 34 are unrestricted. -/
namespace Rule30.Coupler.Adjacent
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal hiding top
open Packet hiding check

def key (a b : Bool) := 0x7ecaf4da + 2^33*a.toNat + 2^32*(!b).toNat

def Gate (x : Row) (d : Int) (a b : Bool) :=
  Lower x d 2 ∧ Has x (d+1) 34 (key a b)

private theorem cell (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i l
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

variable {x : Row} {d : Int} {a b : Bool}

theorem Gate.contacts (h : Gate x d a b) : x (d+34)=a ∧ x (d+33)=(!b) := by
  have e := h.2 33 (by decide)
  have f := h.2 32 (by decide)
  rw [show d+1+↑(33:Nat)=d+34 by omega] at e
  rw [show d+1+↑(32:Nat)=d+33 by omega] at f
  rw [←e,←f]
  cases a <;> cases b <;> decide +kernel

private theorem finish {s : Stage} {ss : List Stage}
    (h : Lower x d 2) (f : s.holds x d) (g : check 2 s ss=true) (l : ss.length=87) :
    trace x d 2 87 ∧ Pulse (run x 87) d := by
  have y := verified h f g
  rw [l] at y
  exact ⟨y.1,y.1.2.phase (by decide),y.2⟩

theorem Gate.fire (h : Gate x d a b) (g : (a && b)=false) :
    trace x d 2 87 ∧ Pulse (run x 87) d := by
  have p := h.2.append (cell x _)
  rw [show d+1+↑(34:Nat)=d+35 by omega] at p
  cases a <;> cases b
  · apply finish h.1 _ bothOK (by decide)
    cases z : x (d+35) <;> rw [z] at p
    · exact ⟨11,by decide,p⟩
    exact ⟨43,by decide,p⟩
  · apply finish h.1 _ bottomOK (by decide)
    cases z : x (d+35) <;> rw [z] at p
    · exact ⟨3,by decide,p⟩
    exact ⟨35,by decide,p⟩
  · apply finish h.1 _ topOK (by decide)
    cases z : x (d+35) <;> rw [z] at p
    · exact ⟨27,by decide,p⟩
    exact ⟨59,by decide,p⟩
  contradiction

theorem Gate.lock (h : Gate x d true true) :
    Off x d ∧ Locked (run x 57) d 59 := by
  have u : rest.holds x d := ⟨39,by decide,h.2⟩
  have e := closed h.1 u restOK
  rw [show restPath.length=57 by decide] at e
  exact e

end Rule30.Coupler.Adjacent
