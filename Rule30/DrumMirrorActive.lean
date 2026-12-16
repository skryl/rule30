import Rule30.DrumMirrorInfinite

/-! One active 39-tick Tern return. In the normalized frame the pin
is at site 2 and the eight packet cells follow at sites 3 through 10. -/
namespace Rule30.DrumMirror.Active
open Rail (Held)
open Packet Plan.Packed Stride
open Recurrent (frame translate)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def commands : List Nat := [352301,493586,479800]
def word (b : Bool) := if b then 212 else 1424
def route (b : Bool) : Rail.Bounds :=
  if b then [(14,"31333"),(11,"33331"),(11,"33331")]
  else [(13,"33313"),(15,"33313"),(11,"33331")]

theorem secure : commands.all safe=true := by decide +kernel

theorem shields : safe 352301=true ∧ ([493586,479800] : List Nat).all safe=true := by
  have e := secure
  rw [commands,List.all_cons,Bool.and_eq_true] at e
  exact e

theorem ordinary : ∀ b : Bool,
    Rail.check 11 (word (!b)) commands (route b) 11 (word b)=true := by decide +kernel

def raw (b : Bool) := join 1 19 352301 (word b)
def before (b : Bool) := evolve (raw b) 8
def change (b : Bool) := EdgeTrain.edit (before b) 13 b
def later (b : Bool) := evolve (change b) 5
def early (b : Bool) := Stride.parse (if b then "1133" else "3131")
def test (b : Bool) : Rail.Bounds :=
  if b then [(10,"33331"),(10,"33313")] else [(12,"33313"),(13,"33331")]

theorem cut : ∀ b : Bool, elapsed (early b)=8 ∧
    checkSteps (before b) 20 30 (raw b) (early b)=true ∧
    (before b).testBit 13=(!b) ∧
    checkSteps (later b) 12 20 (change b) (Stride.parse "311")=true ∧
    Rail.check 3 (if b then 4 else 0) [493586,479800] (test b) 12 (later b)=true :=
  by decide +kernel

variable {b : Bool} {x : Row} {ys : List Nat}

theorem next (h : Held x (commands++ys) 11 (word b)) :
    Held (frame x 3) ys 11 (word (!b)) :=
  h.pass secure (ordinary b)

theorem passage (h : Held x (commands++ys) 11 (word b)) :
    Has (run x 8) (-11) 20 (before b) := by
  have e : Rail.Tape x (352301::493586::479800::ys) := h.tape
  have s : safe 352301=true := shields.1
  have p := (e.next s).1
  have j := sound (p.append h.data) (cut b).2.1
  rw [(cut b).1] at j
  exact j

theorem lit (h : Held x (commands++ys) 11 (word b)) : run x 8 2=(!b) :=
  ((passage h) 13 (by decide)).symm.trans (cut b).2.2.1

def revise (x : Row) (b : Bool) := EdgeTrain.put (run x 8) 2 b

def following (x : Row) (b : Bool) : Row := fun j => run (revise x b) 5 (j-6)

theorem changed (h : Held x (commands++ys) 11 (word b)) :
    Held (following x b) ([493586,479800]++ys) 12 (later b) := by
  constructor
  · have e : Rail.Tape x (352301::493586::479800::ys) := h.tape
    have s : safe 352301=true := shields.1
    have g := (e.next s).2
    intro i lo hi
    refine Eq.trans ?_ (g i lo hi)
    change run (revise x b) 5 (i-6)=run x 13 (i-6)
    rw [show 13=8+5 by rfl,run_add]
    apply light_cone
    intro j _ u
    rw [revise,EdgeTrain.put,if_neg (by omega)]
  have v : Has (revise x b) (-11) 20 (change b) := DrumMirror.replace (passage h) 13 b
  have u := sound v (cut b).2.2.2.1
  rw [show elapsed (Stride.parse "311")=5 by decide] at u
  intro i l
  rw [u i l,following]
  congr 1
  omega

theorem causal (h : Held x (commands++ys) 11 (word b)) : run (revise x b) 31 (-16)=b := by
  have s : ([493586,479800] : List Nat).all safe=true := shields.2
  have u := (changed h).pass s (cut b).2.2.2.2
  have a := u.data 2 (by decide)
  rw [frame] at a
  unfold following at a
  rw [translate,← run_add] at a
  exact a.symm.trans (by cases b <;> decide)

end Rule30.DrumMirror.Active
