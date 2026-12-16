import Rule30.WatchHeadCanalTwinNorTagTape

import Rule30.WatchHeadCanalTwinNorEdit

/-! A finished pair computation supplies the two live input bits
for a cyclic tag computation on the same orbit. The local tape and
the independent stationary alarm agree on emptiness. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Tag
open Rule30.CyclicScan
open Twin (Bits Code)
open ForwardLoom.Braid (view view_run)
open Meter.Thirteen
open TwinGate.Line (Answers)
set_option Elab.async false

def rows (y : Nat → Row) (t n i : Nat) := view (y (t+i)) (source t n)

def Executes (y : Nat → Row) (t n : Nat) (z : Bits) :=
  Terminal (rows y t n) (input z) ∧ Answers y (accepts z) (tick t n) ∧
  ((∃i,Cycle.alarm y i) ↔ Cycle.halt (input z))

variable {x : Row} {y : Nat → Row} {b : Int} {t n j : Nat} {z : Bits}

theorem shift (h : Ready x b z) : Ready (view x b) 0 z := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [view,show b+(0-↑i)=b-↑i by omega]
    exact h.1 i
  · intro i l
    rw [view,show b+(0+1+↑i)=b+1+↑i by omega]
    exact h.2.1 _ l
  intro i l
  rw [view,show b+(0+23+↑i)=b+23+↑i by omega]
  exact h.2.2 _ l

theorem execute (h : Finished y t n z) : Executes y t n z := by
  have a : rows y t n=run (view (y t) (source t n)) := by
    funext i
    rw [rows,h.2.2,view_run]
  refine ⟨?_,h.answers,h.answers.1.trans (outcome _).symm⟩
  rw [a]
  exact localResult (shift h.2.1)

theorem result (p : Code) (z : Bits) (e : Row) (k n : Nat) :
    let x := install p z e k n
    (∀i≤k,Shown (run x (duration i)) (location k n i) (Twin.eval p 0 z i)) ∧
    Executes (run x) (duration k) n (Twin.eval p 0 z k) :=
  ⟨(TwinNor.result p z e k n).1,execute (natural (finalStation p z e k n))⟩

theorem restart (p : Code) (z w : Bits) (e : Row) (k n : Nat) (g : j≤k) :
    let y := replay (install p z e k n) k n j w
    (∀i≤k-j,Shown (y (duration (j+i))) (location k n (j+i)) (Twin.eval p j w i)) ∧
    Executes y (duration k) n (Twin.eval p j w (k-j)) := by
  have q := replaced p z w e k n g
  have u : location k n j=source (duration k) n+23+75*↑(k-j:Nat) := by
    unfold location start base;omega
  rw [u] at q
  have v := execute (joined (finalStation p z e k n).1 q.finish g)
  rw [←u] at v
  exact ⟨(TwinNor.restart p z w e k n g).1,v⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Tag
