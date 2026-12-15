import Rule30.TwoSixValveRotorAlarm

/-!
Two literal storage sites in a 17-cell block. At all four
checkpoints both bits are unchanged. Sites 1 and 2 always
agree in a payload and disagree in the terminal block.
Only the next higher block needs to be a payload.
-/
namespace Rule30.Two.Six.Valve.Rotor
open Ruler (frame)
open Packet (Has evolve)
open Plan.Packed (join)

def block (x y : Bool) := 97350+x.toNat+32*y.toNat
def term := 10

def Checkpoint (t : Nat) := t=0 ∨ t=6 ∨ t=7 ∨ t=8

def Pattern (v : Nat) (x y : Bool) :=
  v.testBit 0=x ∧ v.testBit 5=y ∧ v.testBit 1=v.testBit 2

instance (v : Nat) (x y : Bool) : Decidable (Pattern v x y) := by
  unfold Pattern
  infer_instance

private theorem table (x y a b : Bool) (t : Nat) (p : Checkpoint t) :
    Pattern (evolve (join 1 17 (block x y) (block a b)) t) x y ∧
    let r := evolve (join 1 17 term (block a b)) t
    r.testBit 1≠r.testBit 2 := by
  rcases p with rfl|rfl|rfl|rfl <;> decide +revert +kernel

theorem editable (x y : Bool) (i : Fin 17) :
    (block x y).testBit i.val=
      if i.val=0 then x else if i.val=5 then y else (block false false).testBit i.val :=
  by decide +revert +kernel

variable {x y a b : Bool} {t : Nat} {u : Row} {j : Int} {v : Nat}

private theorem after (h : Has u j 17 v) (k : Has u (j+17) 17 (block a b))
    (p : Checkpoint t) : Has (frame u t) j 6 (evolve (join 1 17 v (block a b)) t) := by
  have g : Has u (j+↑(17:Nat)) 17 (block a b) := k
  have l : t≤8 := by unfold Checkpoint at p;omega
  have e := (h.append g).after (m:=6) t (by omega)
  intro i r
  rw [e i r,frame]
  congr 1
  omega

theorem held (h : Has u j 17 (block x y)) (k : Has u (j+17) 17 (block a b))
    (p : Checkpoint t) :
    frame u t j=x ∧ frame u t (j+5)=y ∧ frame u t (j+1)=frame u t (j+2) := by
  have r := after h k p
  obtain ⟨f,g,e⟩ := (table x y a b t p).1
  rw [r _ (by decide),r _ (by decide)] at e
  rw [r _ (by decide)] at f g
  simpa using And.intro f (And.intro g e)

theorem ends (h : Has u j 17 term) (k : Has u (j+17) 17 (block a b))
    (p : Checkpoint t) : frame u t (j+1)≠frame u t (j+2) := by
  have r := after h k p
  have e := (table false false a b t p).2
  dsimp only at e
  rw [r _ (by decide),r _ (by decide)] at e
  exact e

end Rule30.Two.Six.Valve.Rotor
