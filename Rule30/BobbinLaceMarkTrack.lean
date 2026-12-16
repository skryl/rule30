import Rule30.BobbinLaceMarkGrow

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option Elab.async false

/-! Consume the complete pair prefix. Each mismatch has
shortened its length by 20, so the marker arrives 20 source
steps sooner per error. -/

def sweepAt (n : Nat) := 1190*n+424
def index (n : Nat) := 1300*n+428
def cursor (u : Pairs) := sweepAt u.length + (children (u.flatMap middle)).length
def rest := children rgt
def back (u : Pairs) := rest ++ children (u.flatMap thirds)
def margin (u : Pairs) := List.replicate (20*u.length+8) false ++ back u

variable (u : Pairs)

theorem launch : stamp (input u) 3=sweepAt u.length := by
  rw [stamp,input,time,printedAt,measure,(encoded u).1,(encoded u).2,sweepAt];omega

theorem date : cursor u+4+20*errors u=index u.length := by
  have := (block2 u).2
  unfold cursor sweepAt index;omega

theorem whole :
    line source (input u) (sweepAt u.length)=
      children (u.flatMap middle)++children (tail2 u.length) := by
  rw [←launch,stamp,produced,exact,two,target]
  simp only [children,List.flatMap_append]

theorem current : line source (input u) (cursor u)=
    children (tail2 u.length)++children (u.flatMap thirds) := by
  rw [cursor,sweep (whole u),show phase (sweepAt u.length)=4 by
    apply Fin.ext;change sweepAt u.length%5=4
    unfold sweepAt;omega]
  exact congrArg (fun s : State => children (tail2 u.length)++children s.ones) (block2 u).1

theorem join (a b : Tape) : children (a++b)=children a++children b := by
  rw [children,List.flatMap_append];rfl

theorem silent (k : Nat) :
    children (List.replicate k 3)=List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.replicate_succ,children,List.flatMap_cons,←children,ih]
    rfl

theorem front :
    line source (input u) (cursor u) =
    false::false::false::false::true::margin u := by
  rw [current,tail2,join,join,pad3,silent,margin,List.append_assoc,List.append_assoc,
      List.replicate_succ,List.replicate_succ,List.replicate_succ,List.replicate_succ,
      List.replicate_succ,List.replicate_succ,List.replicate_succ,List.replicate_succ]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
