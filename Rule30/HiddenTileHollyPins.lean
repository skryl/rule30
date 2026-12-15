import Rule30.HiddenTileHollySix

/-! A direct input. Three independently chosen cells are the
only changes among the eight valid tapes. After 156 ticks the
stationary register contains the corresponding three-bit code. -/
namespace Rule30.HiddenTile.Holly.Home.Direct
open Ivy.Bud (Stored check)
open Fir (view)
open Queue (input)

def encode (i : Value) : Value := [0,1,2,6,4,7,5,3][i.val]!
def undo (i : Value) : Value := [0,1,2,7,4,6,3,5][i.val]!
def raw (i : Value) := 2876+(!i.val.testBit 2).toNat+2*(i.val.testBit 1).toNat+
  64*(i.val.testBit 0).toNat
def commands := List.replicate 12 327684
def plans (i : Value) : Two.Feedback.Control.Dense.Steps := [
  [(13,"33331"),(13,"33331"),(16,"33331"),(18,"33331"),(20,"33313"),(22,"33331"),(23,"33331"),(21,"33313"),(23,"31333"),(24,"33331"),(25,"13333"),(23,"3131131")],
  [(14,"33313"),(15,"13333"),(14,"33331"),(15,"33331"),(16,"13333"),(17,"33331"),(19,"33313"),(17,"33313"),(19,"13333"),(20,"33313"),(20,"33331"),(22,"33331")],
  [(13,"33313"),(12,"33331"),(11,"33331"),(11,"33133"),(12,"31333"),(12,"33331"),(11,"33133"),(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331"),(18,"33331")],
  [(11,"33331"),(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331"),(18,"33331"),(20,"33313"),(22,"33331"),(23,"33331"),(21,"33313"),(23,"31333"),(24,"33331")],
  [(14,"33133"),(16,"33313"),(18,"33331"),(20,"33313"),(19,"33331"),(21,"31333"),(19,"33331"),(20,"31333"),(21,"33133"),(23,"31333"),(24,"33331"),(25,"13333")],
  [(13,"33331"),(12,"31333"),(11,"1131313"),(12,"31333"),(12,"33331"),(11,"33133"),(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331"),(18,"33331"),(20,"33313")],
  [(12,"33331"),(13,"33331"),(14,"33331"),(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331"),(18,"33331"),(20,"33313"),(22,"33331"),(23,"33331"),(21,"33313")],
  [(13,"33133"),(16,"33331"),(20,"13333"),(21,"33133"),(23,"31333"),(24,"33331"),(25,"13333"),(23,"3131131"),(20,"33313"),(20,"33331"),(22,"33331"),(23,"33331")]][i.val]!
def program (f : Feed) := batch commands (supply f 0)
def Ready (x : Row) (f : Feed) (i : Value) := Stored (view x 72) (program f) 12 (raw i)
def row (f : Feed) (i : Value) : Row := fun j =>
  if j<72 then program f (j-72) else (raw i).testBit (j-72).toNat

variable {x y : Row} {i : Value} {f : Feed}

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

theorem restores (i : Value) : undo (encode i)=i := by decide +revert
theorem reserved (i : Value) : encode i=4 ↔ i=4 := by decide +revert

theorem bits (i : Value) :
    (raw i).testBit 0=(!i.val.testBit 2) ∧ (raw i).testBit 1=i.val.testBit 1 ∧
    (raw i).testBit 6=i.val.testBit 0 ∧
    ∀u : Fin 12,u.val≠0 → u.val≠1 → u.val≠6 →
      (raw i).testBit u.val=(2876:Nat).testBit u.val := by decide +revert +kernel

theorem direct (w : List Bool) :
    (raw (input w)).testBit 0=w[0]?.getD false ∧
    (raw (input w)).testBit 1=w[1]?.getD false ∧
    (raw (input w)).testBit 6=w[2]?.getD false := by
  have a : ∀x y z : Bool,
      (raw (codeValue [!x,y,z])).testBit 0=x ∧
      (raw (codeValue [!x,y,z])).testBit 1=y ∧
      (raw (codeValue [!x,y,z])).testBit 6=z := by decide +kernel
  exact a _ _ _

theorem safe : commands.all guard=true := by
  have a := Holly.safe 0
  change (guard 327684 && true)=true at a
  have h : guard 327684=true := by simpa using a
  simp [commands,h]

theorem checked (i : Value) :
    check (width (entry (encode i))) (data (entry (encode i))) commands (plans i) 12 (raw i)=true := by
  decide +revert +kernel

theorem mounted (f : Feed) (i : Value) : Ready (row f i) f i := by
  constructor
  · intro j l
    rw [view,row,if_pos (by omega),show (72:Int)+j-72=j by omega]
  intro k _
  rw [view,row,if_neg (by omega),show (72+(0+(↑k:Int))-72).toNat=k by omega]

theorem Ready.after (g : Ready x f i) : Aligned (run x 156) f 0 (encode i) := by
  have a : Held (Recurrent.frame (view x 72) 12) (supply f 0) (entry (encode i)) :=
    route safe g (checked i)
  have e : Recurrent.frame (view x 72) 12=run x 156 := by
    funext j
    rw [Recurrent.frame,Fir.view_run,view,show (72:Int)+(j-6*↑(12:Nat))=j by omega]
  rwa [e] at a

theorem Ready.read (g : Ready x f (input w)) :
    x 72=w[0]?.getD false ∧ x 73=w[1]?.getD false ∧ x 78=w[2]?.getD false :=
  ⟨(g.word 0 (by decide)).symm.trans (direct w).1,
    (g.word 1 (by decide)).symm.trans (direct w).2.1,
    (g.word 6 (by decide)).symm.trans (direct w).2.2⟩

end Rule30.HiddenTile.Holly.Home.Direct
