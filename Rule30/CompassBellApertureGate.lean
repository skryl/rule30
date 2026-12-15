import Rule30.CompassBellApertureShield
import Rule30.CompassBellGate

/-!
For one installed Bell launch, a five-site spacer rejects all four
negative launch classes on every tick. On the positive class the
station first reports on pass 13 at ticks 53 and 54. The classification
uses rays 10 through 58 inclusive. No lower register is retained here,
so the result concerns the installed command alone.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture

namespace Socket
open Pulse (Word)
open Rule30.Plan (Target)

def attach (x : Row) : Tape := fun i =>
  if i<5 then (19:Nat).testBit i else x (↑i+5)

def Shows (v : Tape) (a : Bool) (h : Option Bool) :=
  ∀ i<54, v i=attach (screen (label a h)) i

theorem reads (p : Target) (z j : Nat) (w : Word) :
    Shows (attach (row p z j w)) (armed p j) w.head? := by
  intro i hi
  rw [attach,attach]
  split
  · rfl
  have e := atRay (launch p z j w) (i+5) (by omega)
  rw [residue,show (↑(i+5:Nat):Int)=↑i+5 by omega] at e
  exact e

private theorem read {v : Tape} {a : Bool} {h : Option Bool} {m x : Nat}
    (b : Shows v a h) (lt : m≤54)
    (q : ∀ i : Fin m, attach (screen (label a h)) i=x.testBit i) :
    Matches v m x := fun i hi => (b i (by omega)).trans (q ⟨i,hi⟩)

theorem report {v : Tape} (b : Shows v true (some true)) : First (board 4 v) 53 := by
  have e : Matches v 54 0x1fb5dc7f382513 := read b (by decide) (by decide +kernel)
  have a : Waiting 4 v 13 := before e (by decide) (by decide +kernel)
  apply a.first (by decide)
  rw [comparison e (by decide)]
  decide +kernel

theorem quiet {v : Tape} {a : Bool} {h : Option Bool}
    (b : Shows v a h) (off : ¬(a=true ∧ h=some true)) :
    ¬∃ t, Heard (board 4 v) t := by
  cases h with
  | none =>
    cases a <;>
      exact Shield.entry (n:=2) (x:=0x1771f3) (read b (by decide) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
  | some c =>
    cases a <;> cases c
    · exact Shield.entry (n:=5) (x:=0x14cf259f3) (read b (by decide) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Shield.entry (n:=2) (x:=0x63ed3) (read b (by decide) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    · exact Shield.entry (n:=2) (x:=0x1613b3) (read b (by decide) (by decide +kernel))
        (by decide +kernel) (by decide +kernel)
    exact False.elim (off ⟨rfl,rfl⟩)

theorem exact {v : Tape} {a : Bool} {h : Option Bool} (b : Shows v a h) :
    (∃ t, Heard (board 4 v) t) ↔ a=true ∧ h=some true := by
  constructor
  · intro u
    exact Classical.byContradiction (fun q => quiet b q u)
  rintro ⟨rfl,rfl⟩
  exact ⟨53,(report b).1⟩

theorem launch (p : Target) (z j : Nat) (w : Word) :
    (∃ t, Heard (board 4 (attach (row p z j w))) t) ↔
      phase p j=p.mark ∧ w.head?=some true := by
  rw [exact (reads p z j w),armed,decide_eq_true_eq]

end Socket
end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture
