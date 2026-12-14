import Rule30.Quad.CarryDispatch

/-!
A detector result supplies two opposite controls for the next
detector. A replacement of the result sets both. A separate
comparison toggles just one of these physical controls.
-/
namespace Rule30.Quad.Carry
open Compact (processor AtRead alarm)
open Fresh (assign)
open Station (Ready)
open Parity.Choice (toggle Pair finish)

variable {x : Row} {b : Bool}

theorem writeRead (h : AtRead x) (v : Bool) : AtRead (assign x 1 v) := by
  intro i
  rw [assign,if_neg (by omega)]
  exact h i

theorem transmitted (h : AtRead x) :
    run x 240 3=(!(x 1)) ∧ run x 241 1=x 1 := by
  obtain ⟨a,b⟩ := cells (Parity.Choice.finish h)
  rw [←run_add,show 237+3=240 by decide] at a
  rw [←run_add,show 237+4=241 by decide,Bool.not_not] at b
  exact ⟨a,b⟩

theorem set (h : AtRead x) (v : Bool) :
    run (assign x 1 v) 240 3=(!v) ∧ run (assign x 1 v) 241 1=v := by
  have z := transmitted (writeRead h v)
  rw [show assign x 1 v 1=v by simp [assign]] at z
  exact z

def issued (x : Row) (p q : Bool) :=
  let y := assign (run x 240) 3 p
  run (assign (run y 1) 1 q) 31

theorem actual (x : Row) : issued x (run x 240 3) (run x 241 1)=run x 272 := by
  rw [issued,unchanged,←run_add,show 240+1=241 by decide,unchanged,←run_add]

theorem nextGate (h : AtRead x) (q : x 1=false) (p v : Bool) :
    AtRead (issued x p v) ∧ issued x p v 1=gate p v (run x 272 1) := by
  have r := Parity.Choice.finish h
  rw [q] at r
  have e := computation r p v
  rw [submit,hold,←run_add x 237 3,←run_add x 237 35,
    show 237+3=240 by decide,show 237+35=272 by decide] at e
  exact e

def after (x : Row) (k : Nat) (j : Int) :=
  run (toggle (run x k) j) (272-k)

def Used (x : Row) (k : Nat) (j : Int) (neg : Bool) :=
  (∀ v, run (assign x 1 v) k j=(v ^^ neg)) ∧
  run x k j=(x 1 ^^ neg) ∧
  Pair (run x 272) (after x k j)

theorem positiveLink (h : AtRead x) (q : run x 272 1=true) : Used x 241 1 false := by
  have r := Parity.Choice.finish h
  have t : run (run x 237) 35 1=true := by rw [←run_add];exact q
  have m := flipped r t
  rw [←run_add x 237 4,show 237+4=241 by decide] at m
  have a := reading r
  rw [←run_add,show 237+35=272 by decide] at a
  refine ⟨fun v => by rw [(set h v).2,Bool.xor_false],by rw [(transmitted h).2,Bool.xor_false],
    a,m.1,?_⟩
  rw [q]
  exact m.2

theorem negativeLink (h : AtRead x) (q : x 1=false) (r : run x 272 1=false) :
    Used x 240 3 true := by
  have m := Parity.Choice.finish h
  rw [q] at m
  have z := (hot m).2.1
  rw [altered,←run_add x 237 3,show 237+3=240 by decide,←run_add (toggle (run x 240) 3) 1 31,show 1+31=32 by decide] at z
  have g : AtRead (run x 272) := by
    rw [show 272=237+35 by decide,run_add]
    exact reading m
  refine ⟨fun v => by rw [(set h v).1,Bool.xor_true],by rw [(transmitted h).1,Bool.xor_true],
    g,?_,?_⟩
  · exact z.1
  rw [r]
  exact z.2

end Rule30.Quad.Carry
