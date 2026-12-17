import Rule30.BobbinTritGateRead

/-! All four input rows at once, at common source command numbers.
The detector, control input, clock base and input length are shared.
The observations need not occur at the same physical times. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Gate
open HiddenTile.Ivy.Fifo (Word line)
open Weft (Port)
set_option Elab.async false
set_option maxRecDepth 12000

def counterweight (a b : Bool) := others (digit a)++(others (digit b)++others 1)
def program (a b : Bool) := wire a b (counterweight a b)
def selected (y : Word) (i : Nat) := (y[i]?).getD false
def circuit (f : Word → Bool) : Port where
  accept := f
  code _ y := raw (program (selected y 0) (selected y 1))
  size := 15*9+4
  width _ _ := by rw [rawSize];rfl
  safe _ _ _ := ongoing (loaded _) (List.cons_ne_nil _ _)

theorem balanced (a b : Bool) : Balanced (program a b) 3 := by
  intro n
  have f := tripleWidth (digit a) n
  have g := tripleWidth (digit b) n
  have h := tripleWidth 1 n
  rw [program,wire,layerCons,layerCons,layerCons,counterweight,layerAppend,layerAppend]
  simp only [List.length_append,width]
  omega

variable (f : Word → Bool) (x : Word)

def date (n : Nat) := sweep (circuit f) x [false,false] (program false false) n
def inputA (r : Nat) := date f x (3*r)+first r
def inputB (r : Nat) := date f x (3*r)+second r
def readout (r : Nat) := date f x (3*r+1)+third r

theorem same (a b : Bool) (n : Nat) :
    sweep (circuit f) x [a,b] (program a b) n=date f x n :=
  sameTime (balanced a b) (balanced false false) _ _

theorem chronology (r : Nat) :
    date f x (3*r)<inputA f x r ∧ inputA f x r<inputB f x r ∧
    inputB f x r<date f x (3*r+1) ∧ date f x (3*r+1)<readout f x r ∧
    readout f x r<date f x (3*r+2) := by
  let a := false
  let b := false
  have h := order r a b (counterweight a b)
  change _ ∧ second r<(layer (program a b) (3*r)).length ∧
    third r<(layer (program a b) (3*r+1)).length at h
  unfold inputA inputB readout
  rw [←same _ _ a b,←same _ _ a b (3*r+1),←same _ _ a b (3*r+2)]
  unfold sweep
  simp only [time]
  have p : 0<first r := by unfold first;omega
  have u : 0<third r := by unfold third;omega
  omega

theorem physical (e : f x=false) (a b : Bool) (r : Nat) :
    let c := circuit f
    let y := [a,b]
    3*r<Weft.time c.task x y (date f x (3*r)) ∧
    Seen c x y (inputA f x r) 2 a ∧ Seen c x y (inputB f x r) 2 b ∧
    Seen c x y (readout f x r) 2 (nor a b) := by
  have g : (circuit f).code x [a,b]=raw (wire a b (counterweight a b)) := rfl
  have q := repeated _ _ _ (show (circuit f).accept x=false from e) g r
  dsimp only at q
  rw [←program,same,same] at q
  exact ⟨q.1,q.2.2⟩

theorem distinct (e : f x=false) (a b z t : Bool) (h : nor a b≠nor z t) (r : Nat) :
    Weft.Distinct (circuit f).task x [a,b] [z,t] (readout f x r) :=
  Weft.separate (circuit f).task x [a,b] [z,t] e rfl
    (physical f x e a b r).2.2.2.2.2.1 (physical f x e z t r).2.2.2.2.2.1 h

end Rule30.ForwardLoom.Bobbin.Trit.Gate
