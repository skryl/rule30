import Rule30.CopperDuoPaths

/-! A physical two-input NAND on adjacent portions of a Canal packet
sender. The two physical sites hold a and the complement of b.
No joint function of the two inputs is in the preamble. -/
namespace Rule30.Copper.Duo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Queue.Tower.Sentry.Canal

def key (a b : Bool) :=
  0x018b50c7 + (if a then 2^30 else 0) + (if b then 0 else 2^28 : Nat)

def Extra (x : Row) (d : Int) :=
  x (d+32)=true ∨ ∀ i<4,x (d+32+↑(i:Nat))=false

def Enabled (x : Row) (d : Int) (a b : Bool) :=
  Lower x d 4 ∧ Packet.Has x (d+1) 31 (key a b) ∧ Extra x d

def active (a b : Bool) := (a && b)=false

variable {x : Row} {d : Int} {a b : Bool}

theorem shut (g : Enabled x d true true) : Off x d :=
  (Coupler.closed g.1 (show sleepWord.holds x d from ⟨32,by decide,g.2.1⟩) sleepOK).1

private theorem projected {s : Stage} {p : List Stage}
    (h : Lower x d 4) (u : s.holds x d) (e : check 4 s p=true) (l : p.length=72) :
    trace x d 4 72 ∧ Queue.Tower.Sentry.Canal.Pulse (run x 72) d := by
  have f := verified h u e
  rw [l] at f
  exact ⟨f.1,f.1.2.phase (by decide),f.2⟩

theorem blast (g : Enabled x d a b) (e : active a b) :
    trace x d 4 72 ∧ Queue.Tower.Sentry.Canal.Pulse (run x 72) d := by
  obtain ⟨l,w,u⟩ := g
  cases a <;> cases b
  · exact projected l (show bothWord.holds x d from ⟨8,by decide,w⟩) bothOK (by decide)
  · rcases u with h|h
    · have y : Packet.Has x (d+1+↑(31:Nat)) 1 1 := by
        intro i hi
        rw [show i=0 by omega,show d+1+↑(31:Nat)+↑(0:Nat)=d+32 by omega,h];rfl
      exact projected l (show highWord.holds x d from ⟨32,by decide,w.append y⟩) highOK (by decide)
    have y : Packet.Has x (d+1+↑(31:Nat)) 4 0 := by
      intro i hi
      rw [show d+1+↑(31:Nat)=d+32 by omega,h i hi]
      simp
    exact projected l (show flatWord.holds x d from ⟨0,by decide,w.append y⟩) flatOK (by decide)
  · exact projected l (show singleWord.holds x d from ⟨40,by decide,w⟩) singleOK (by decide)
  contradiction

theorem contacts (g : Enabled x d a b) : x (d+31)=a ∧ x (d+29)=(!b) := by
  have u := g.2.1 30 (by decide)
  have v := g.2.1 28 (by decide)
  rw [show d+1+↑(30:Nat)=d+31 by omega] at u
  rw [show d+1+↑(28:Nat)=d+29 by omega] at v
  rw [←u,←v]
  cases a <;> cases b <;> decide +kernel

theorem downstream (g : Enabled x d a b) (n : Nat) :
    (∃ t,hit (run x t) (d-41*↑n)) ↔ active a b := by
  constructor
  · rintro ⟨t,h⟩
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    exact False.elim (shut g n t h)
  intro h
  have k := blast g h
  exact ⟨_,(deliver k.1 k.2 n).1.1⟩

end Rule30.Copper.Duo
