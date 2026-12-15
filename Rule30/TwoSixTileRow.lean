import Rule30.TwoSixTileGate

/-!
All the arithmetic digits in parallel, including a new high digit.
Increasing significance runs to the left. The infinite zero padding
is periodic and independent of the operand in each of the three layouts.
-/
namespace Rule30.Two.Six.Tile

def extend (w : Word) (i : Int) := if i<0 then 0 else w i.toNat

def row (p : Nat) (w : Word) : Row := fun j =>
  field p (extend w (-(j/15))) (j%15)

def site (i : Nat) := -15*(i:Int)

theorem fit (p : Nat) (w : Word) (i : Int) :
    Fits (row p w) (-15*i) p (extend w i) := by
  intro j l r
  rw [row,show -((-15*i+j)/15)=i by omega,show (-15*i+j)%15=j by omega]

theorem entry (p : Nat) (w : Word) (i : Nat) : Fits (row p w) (site i) p (w i) := by
  simpa [extend,site] using fit p w i

theorem lower (p : Nat) (w : Word) (i : Nat) : Fits (row p w) (site i+15) p (prev w i) := by
  have h := fit p w ((i:Int)-1)
  rw [show -15*((i:Int)-1)=site i+15 by unfold site;omega] at h
  cases i with
  | zero => exact h
  | succ k => simpa [prev,extend] using h

theorem higher (p : Nat) (w : Word) (i : Nat) :
    Fits (row p w) (site i-15) p (w (i+1)) := by
  rw [show site i-15=site (i+1) by unfold site;omega]
  exact entry _ _ _

theorem flags (x y : Nat) :
    let r := row forward (digit (Prime.pack x y))
    run r 1 10=decide (x≠0) ∧ run r 6 5=decide (y≠0) := by
  have u := test (entry forward (digit (Prime.pack x y)) 0)
    (higher _ _ _) (Nat.mod_lt _ (by decide))
  simpa [site,(first x y).1,(first x y).2] using u

theorem parallel (m : Mode) (w : Word) (h : ∀ i, w i<6) (i : Nat) :
    read (run (row (code m) w) 7) (site i) m=update m w i := by
  have l : prev w i<6 := by cases i with
    | zero => exact (by decide : 0<6)
    | succ j => exact h j
  have t := higher (code m) w (i+1)
  rw [show site (i+1)=site i-15 by unfold site;omega] at t
  exact action (lower _ _ i) (entry _ _ i) (higher _ _ i) t l (h i) (h (i+1))

theorem arithmetic (m : Mode) (n i : Nat) :
    read (run (row (code m) (digit n)) 7) (site i) m=digit (Six.arithmetic m n) i := by
  rw [parallel m (digit n) (fun k => Nat.mod_lt _ (by decide)),local_digit]

theorem finite (m : Mode) (xs : List Nat) (h : Allowed xs) (i : Nat) :
    read (run (row (code m) (data xs)) 7) (site i) m=data (sweep m 0 xs) i := by
  rw [parallel m _ h,output]

theorem padding (p : Nat) (xs : List Nat) (j : Int) (h : 15≤j ∨ j≤ -15*(xs.length:Int)) :
    row p (data xs) j=field p 0 (j%15) := by
  rw [row,extend]
  split
  · rfl
  rw [data,List.getElem?_eq_none (by omega)]
  rfl

end Rule30.Two.Six.Tile
