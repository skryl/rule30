import Rule30.BobbinLogicReturnCallsEdit

/-! A selected bit controls simultaneous edits at all addresses.
The following program can depend on the same bit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def modify (m n : Nat) (c : Bool → Edits) (f : Pairing) :=
  lookup m n fun b => edit flat (m+(n+1)) (c b) (f b)

def literal (f : Code) (w : Word) := Energy.literal 0 (row f w)

theorem installed (f : Code) (w : Word) : scan 0 (literal f w)=load f w :=
  Energy.install _ _

theorem update (b : Bool) (xs ys : Word) (c : Bool → Edits) (f : Pairing) :
    turns (load (modify xs.length ys.length c f) (xs++b::ys)) 50 =
      load (f b) (applyAll (c b) (xs++b::ys)) := by
  rw [modify,show 50=12+38 by rfl,turns.add,read]
  have g := parallel (xs++b::ys) (c b) (f b)
  rw [List.length_append,List.length_cons] at g
  exact g

theorem binary (b : Bool) (xs ys : Word) (c : Bool → Edits) (f : Pairing) :
    let w := literal (modify xs.length ys.length c f) (xs++b::ys)
    Fifo.read w (stamp w 50)=load (f b) (applyAll (c b) (xs++b::ys)) := by
  dsimp only
  rw [Fifo.exact,installed,update]

theorem drains_iff (b : Bool) (xs ys : Word) (c : Bool → Edits) (f : Pairing) :
    let w := literal (modify xs.length ys.length c f) (xs++b::ys)
    (∃t,line source w t=[]) ↔ drains (load (f b) (applyAll (c b) (xs++b::ys))) := by
  dsimp only
  rw [Fifo.halt,installed,Depth.drop _ 50,update]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory
