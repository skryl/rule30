import Rule30.CompassPerchWall

/-!
One six-cell spatial word and one six-tick column are absent from
the entire wall. At the selected phase an isolated difference from
the wall completes both words at the same spacetime point.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Perch

open Ruler (frame)

def across (x : Row) (j : Int) : Bool :=
  !x j && !x (j+1) && x (j+2) && x (j+3) && x (j+4) && x (j+5)

def down (x : Row) (j : Int) : Bool :=
  x j && !run x 1 j && !run x 2 j && run x 3 j && !run x 4 j && !run x 5 j

def cross (x : Row) (j : Int) : Bool :=
  across (run x 5) (j+5) && down x (j+5)

def translate (x : Row) (j : Int) : Row := fun i => x (j+i)

theorem translated (x : Row) (j : Int) (t : Nat) (i : Int) :
    run (translate x j) t i=run x t (j+i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,Int.add_sub_assoc,Int.add_assoc]

theorem slide (x : Row) (j : Int) (t : Nat) :
    translate (frame x t) j=frame (translate x j) t := by
  funext i
  simp only [frame,translate,Int.add_assoc]
  exact (translated x j t _).symm

theorem moved (d j : Int) :
    translate (wall d) j=wall ((d-j)%155) := by
  funext i
  rw [translate,wall,wall]
  congr 2
  omega

theorem coupler (x : Row) (j : Int) : cross (translate x j) 0=cross x j := by
  simp only [cross,down,across,translated,translate,Int.add_assoc,Int.zero_add]

def exampleRow : Row := fun i => wall 44 i ^^ decide (i=0)

theorem signal : cross exampleRow 0=true := by decide +kernel

theorem confined {x y : Row} {j : Int}
    (h : ∀ i, j≤i → i≤j+15 → x i=y i) : cross x j=cross y j := by
  have f (n : Nat) (a : n≤5) (i : Int) (lo : j+5≤i) (hi : i≤j+10) :
      run x n i=run y n i := light_cone (fun i _ _ => h _ (by omega) (by omega))
  simp only [cross,across,down]
  repeat' first | rw [h _ (by omega) (by omega)] | rw [f _ (by omega) _ (by omega) (by omega)]

theorem wallAcross (d : Fin 155) :
    across (wall d.val) 0=false ∧ across (frame (wall d.val) 1) 0=false := by
  decide +revert +kernel

end Rule30.Rotor.Front.Pair.Compass.Perch
