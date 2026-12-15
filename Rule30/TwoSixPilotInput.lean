import Rule30.TwoSixPilot

/-!
Precompensate a finite binary input by the known half-width.
This permutes phases at each fixed input length and neither pads
the patch nor encodes any future instructions or observations.
-/
namespace Rule30.Two.Six.Pilot
open Ray.Field (Board Calibrated board kept edge)
open Ray (bank)
open Transit.Post (ray rays)
open Ruler (frame)
open Log (after_add)

def offset (w : List Bool) := (board w).width/2

def rephase (w : List Bool) :=
  let a := Ray.Fast.phase w+offset w
  List.ofFn fun j : Fin w.length => Ray.Fast.cell a (Ray.Fast.distance j.val)

def install (w : List Bool) := board (rephase w)

def encoder : Encoding :=
  {Ray.Field.encoder with
    start w := Ray.Field.encoder.start (rephase w)
    data w := Ray.Field.encoder.data (rephase w)}

theorem physical (w : List Bool) : encoder.row w=(install w).row := rfl

theorem length (w : List Bool) : (rephase w).length=w.length := List.length_ofFn

theorem width (w : List Bool) : (install w).width=(board w).width := by
  simp only [install,board,Ray.Field.depth,length]

theorem phase (w : List Bool) :
    Ray.Stored.phase (rephase w)=(Ray.Stored.phase w+offset w)%2^w.length := by
  rw [Ray.Stored.phase,length]
  apply Ray.Boundary.recover
  intro j l
  dsimp only
  rw [List.getElem?_eq_getElem (by rw [length];assumption),Option.getD_some]
  simp only [rephase,← Ray.Fast.packed,List.getElem_ofFn,Ray.Fast.cell_eq,Ray.Fast.coordinate,Ray.raw]

variable {w : List Bool}

theorem installed (a : 5<w.length) (j : Int) (l : ray (w.length-1)≤j) :
    (install w).row j=bank (Ray.Stored.phase w+offset w) j := by
  rw [install,kept _ _ (by rw [length];assumption),phase]
  have g : ray w.length<j := by
    exact Int.lt_of_lt_of_le (rays.earlier (show w.length-1<w.length by omega)) l
  exact (Ray.Boundary.reduce _ _ g).symm

theorem higher {i : Nat} (a : i<w.length) : ray (w.length-1)≤ray i := by
  rcases Nat.eq_or_lt_of_le (show i≤w.length-1 by omega) with d|d
  · rw [d];exact Int.le_refl _
  exact Int.le_of_lt (rays.earlier d)

theorem calibrated (a : 5<w.length) : Calibrated (install w) := by
  have b := higher a
  rw [Ray.positions.2.2] at b
  exact ⟨⟨_,fun j l => installed a j (by omega)⟩,
    ⟨_,by simp only [install,board,Ray.Field.left];omega,edge _⟩⟩

theorem armed (a : 5<w.length) (i : Nat) (l : i<w.length) :
    (project (install w) w.length).read i=w[i] := by
  let b := Ray.Stored.phase w+offset w
  let d := wait (offset w) w.length
  have h := calibrated a
  have r := higher l
  have g : ∀ j≥ray i,(install w).row j=bank b j := fun j z =>
    installed a j (Int.le_trans r z)
  have e := Ruler.same g d _ (Int.le_refl _)
  have q : (b+d)%2^w.length=Ray.Stored.phase w%2^w.length := by
    rw [show b+d=Ray.Stored.phase w+(offset w+d) by unfold b;omega,Nat.add_mod,
      show (offset w+d)%2^w.length=0 from aligned _ _,Nat.add_zero,Nat.mod_mod]
  have k := (Ray.lock 0 (fun j => w[j]?.getD false) w.length).2 i l
  simp only [Nat.zero_add,Ray.raw,List.getElem?_eq_getElem l,Option.getD_some] at k
  rw [project,width,Board.read,h.stable,h.agreement b i g]
  change frame (install w).row d (ray i)=_
  rw [e,bank,←Ruler.add]
  change bank (b+d) (ray i)=_
  rw [Ray.Boundary.reduce _ _ (rays.earlier l),q,←Ray.Boundary.reduce _ _ (rays.earlier l)]
  exact k

theorem preserved (a : 5<w.length) (t i : Nat) (l : i<w.length) :
    read ((install w).after t) i=w[i] := by
  rw [invariant (calibrated a),←projected (calibrated a) l,armed a i l]

end Rule30.Two.Six.Pilot
