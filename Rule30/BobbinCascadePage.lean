import Rule30.BobbinCascadeCard

namespace Rule30.ForwardLoom.Bobbin.Fifo.Cascade
open Action (act below)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def cards (w : Word) := w.flatMap card

theorem tally (s : Phase) (w : Word) :
    act (cards w) (pair s)=pair (visitAt s w.length) := by
  induction w generalizing s with
  | nil => exact Action.none _
  | cons a w ih =>
    rw [cards,List.flatMap_cons,Action.append,independent,←cards,ih,List.length_cons,
      Nat.add_comm,later]
    rfl

theorem localWrite (s : Phase) (x y : Word) (b : Bool) :
    below (cards (x++b::y)) (pair s) =
      below (cards x) (pair s) ++
      (child (visitAt s x.length) b ++ below (cards y) (pair (visitAt s (x.length+1)))) := by
  rw [show cards (x++b::y) = cards x ++ (card b ++ cards y) by simp [cards],
    Action.below.product,tally,Action.below.product,independent]
  rfl

def entry (w : Word) : State := ⟨0,cards w⟩
def start (w : Word) : Phase := (0,(turn (entry w)).write)

theorem sourceWrite (w : Word) :
    (turn (turn (entry w))).ones=below (cards w) (pair (start w)) := rfl

theorem raw (w : Word) :
    read (install (entry w)) (stamp (install (entry w)) 4)=turn (turn (entry w)) := by
  rw [Fifo.exact,turns.add _ 2 2,install,transduction,chosen]
  rfl

def second (w : Word) :=
  (read (install (entry w)) (stamp (install (entry w)) 4)).ones

theorem flag (x y : Word) (b : Bool) :
    let w := x++b::y
    let s := start w
    ((second w).drop (below (cards x) (pair s)).length).take 4 =
      label (visitAt s x.length) b := by
  dsimp only
  rw [second,raw,sourceWrite,localWrite,List.drop_left,List.take_append_of_le_length (wide _ _)]
  rfl

theorem startEq (x y : Word) (g : x.length=y.length) : start x=start y := by
  have d : act (cards x) (pair (0,0))=act (cards y) (pair (0,0)) := by rw [tally,tally,g]
  simp only [pair,act] at d
  exact congrArg (Prod.mk (0:Digit)) (List.cons.inj d).1

end Rule30.ForwardLoom.Bobbin.Fifo.Cascade
