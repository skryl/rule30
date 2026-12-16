import Rule30.WatchHeadCanalDyadReturn

import Rule30.WatchHeadCanalDyadEdits
import Rule30.WatchHeadCanalDyadVerdict

/-! The arbitrary-record result uses the calibrated Queue reader.
The separate two-record result uses a single stationary pattern. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
open Compass.Pulse (Word)

theorem unbounded (w : Word) (g : w≠[]) (k : Nat) :
    let c := (stock w).clock w
    let i := Binary.elapsed program (tape w) (2*k)
    (∀j : Fin w.length,c.x (42+↑j.val)=w.get j) ∧
    Binary.Loaded c program ∧
    Binary.parse c 4 (c.row i) (2*k) (tape (rotate w k))=true ∧
    current w (2*w.length)=init (w.map Bool.not) ∧
    current w (4*w.length)=init w :=
  ⟨installed w,Plate.loaded ..,Plate.rotation _ _ g k,invert w,restore w⟩

theorem result (a b : Bool) :
    Binary.Loaded (sender a b) program ∧ board a b 95=a ∧ board a b 92=b ∧
    (∀t,alarm.fires (run (board a b) t) ↔
      (a=false ∧ t=early b) ∨ (b=false ∧ t=late a false)) ∧
    (alarm.eventually (board a b) ↔ a=false ∨ b=false) := by
  refine ⟨Plate.loaded ..,(input a b).1,(input a b).2,Dyad.exact a b,?_⟩
  constructor
  · rintro ⟨t,h⟩
    rcases (Dyad.exact a b t).mp h with ⟨r,_⟩|⟨r,_⟩
    · exact Or.inl r
    exact Or.inr r
  rintro (r|r)
  · exact ⟨early b,(Dyad.exact a b _).mpr (.inl ⟨r,rfl⟩)⟩
  exact ⟨late a false,(Dyad.exact a b _).mpr (.inr ⟨r,rfl⟩)⟩

theorem independent (p q : Bool) :
    let y := history false false p q
    ((∃t<1330,alarm.fires (y t)) ↔ p=false) ∧
    ((∃t≥1330,alarm.fires (y t)) ↔ q=false) := by
  have g : Valid false false p q := by simp [Valid]
  simpa only [true_and] using And.intro (head false false p q g) (tail false false p q g)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
