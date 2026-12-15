import Rule30.TwoSixValveNativeDispatch

/-!
A three-way exclusive control on the same unmodified launch.
The raw Y command steers two subsequent samples on a single
adjacent ray, even in both single-site intervention experiments.
-/
namespace Rule30.Two.Six.Valve.Native.Priority
open Packet (evolve)
open Ruler (frame)

structure Flags where
  decY : Bool
  halt : Bool
  decX : Bool
  deriving DecidableEq, Repr

def Flags.oneHot (s : Flags) :=
  s.decY.toNat+s.halt.toNat+s.decX.toNat=1

def route (x : Nat) (b : Bool) : Flags :=
  ⟨b,decide (x=0) && !b,decide (0<x) && !b⟩

def expected (x y : Nat) := route x (decide (0<y))

theorem exclusive (x : Nat) (b : Bool) : (route x b).oneHot := by
  cases x <;> cases b <;> simp [Flags.oneHot,route]

/-- The lower control ray is sampled twice, from the same row. -/
def finish (z : Row) : Flags := ⟨z (-8),frame z 24 (-9),frame z 70 (-9)⟩

def read (z : Row) := finish (frame z 27)
def edit (z : Row) (b : Bool) := force (frame z 27) (-8) b

private def modified (d : Digit) (b : Bool) :=
  let w := evolve (word d) 27
  if w.testBit 2=b then w else w ^^^ 4

set_option maxRecDepth 2000 in
private theorem circuit (d : Digit) (b : Bool) :
    (evolve (word d) 27).testBit 2=(!decide (d.val%3≠0)) ∧
    (evolve (modified d b) 24).testBit 1=(decide (d.val%2=1) && !b) ∧
    (evolve (modified d b) 70).testBit 1=((!decide (d.val%2=1)) && !b) := by
  decide +revert +kernel

variable {z : Row} {x y : Nat}

private theorem forced {d : Digit} (h : Shows z (word d)) (b : Bool) :
    Shows (edit z b) (modified d b) := by
  intro i
  by_cases u : i=2
  · subst i
    rw [edit,force,if_pos (by decide)]
    dsimp only [modified]
    split
    · assumption
    rename_i y
    rw [Nat.testBit_xor,show (4:Nat).testBit 2=true by decide]
    exact (show ∀ x y : Bool, x≠y → (x ^^ true)=y by decide) _ _ y
  rw [edit,force,if_neg (by omega),←h.after]
  dsimp only [modified]
  split
  · rfl
  have c : (4:Nat).testBit i=false := by
    by_cases l : i<2
    · have y : ∀ j : Fin 2, (4:Nat).testBit j.val=false := by decide
      exact y ⟨i,l⟩
    exact Nat.testBit_lt_two_pow (Nat.pow_lt_pow_of_lt (show 1<2 by decide) (show 2<i by omega))
  rw [Nat.testBit_xor,c,Bool.xor_false]

theorem single (z : Row) (j : Int) : edit z true j≠edit z false j ↔ j= -8 := by
  by_cases e : j= -8 <;> simp [edit,force,e]

theorem control (h : Shows z (word (leading x y))) (b : Bool) :
    finish (edit z b)=route x b := by
  have v := forced h b
  obtain ⟨_,a,c⟩ := circuit (leading x y) b
  have r := ((v.after 24) 1).symm.trans a
  have s := ((v.after 70) 1).symm.trans c
  change frame (edit z b) 24 (-9)=_ at r
  change frame (edit z b) 70 (-9)=_ at s
  rw [(tests x y).1] at r s
  rw [finish,r,s]
  have t : edit z b (-8)=b := by simp [edit,force]
  rw [t]
  cases x <;> simp [route]

theorem natural (h : Shows z (word (leading x y))) : read z=expected x y := by
  have g := ((h.after 27) 2).symm.trans (circuit (leading x y) false).1
  change frame z 27 (-8)=_ at g
  rw [(tests x y).2,show (!decide (y=0))=decide (0<y) by cases y <;> simp] at g
  have f : edit z (decide (0<y))=frame z 27 := by
    funext j
    unfold edit force
    split
    · subst j;exact g.symm
    rfl
  rw [read,←f,control h];rfl

theorem locations (r : Row) (t : Nat) :
    read (frame r t)=⟨run r (t+27) (↑t+19),run r (t+51) (↑t+42),run r (t+97) (↑t+88)⟩ := by
  rw [read,finish,←Ruler.add,←Ruler.add,←Ruler.add,frame,frame,frame]
  congr 2 <;> omega

end Rule30.Two.Six.Valve.Native.Priority
