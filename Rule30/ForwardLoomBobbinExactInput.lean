import Rule30.ForwardLoomBobbinExactBus

/-! Install each input bit in one fixed-width slot, preceding
the gate sequence logically. Raw X/Y choices have a fixed suffix
of one zero. The same tape contains both independent continuations. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Exact
open HiddenTile.Ivy.Fifo (Word line)
open Action (Gate answers result labels label)

def literal (b : Bool) : Gate := fun _=>b
def lift (g : Gate) : Gate := fun v=>g v.tail
def stages (u : Word) (gs : List Gate) := u.map literal++gs.map lift

theorem stages.size (u : Word) (gs : List Gate) :
    (stages u gs).length=u.length+gs.length := by simp [stages]

theorem stages.eval (u : Word) (gs : List Gate) :
    answers [false] (stages u gs)=result u gs := by
  have e (v : Word) : answers (false::v) (gs.map lift)=answers v gs := by
    induction gs generalizing v with
    | nil => rfl
    | cons g gs ih =>
      rw [List.map_cons,answers,answers]
      exact congrArg (List.cons _) (ih _)
  have f (v u : Word) :
      answers (false::v) (stages u gs)=u++answers (v++u) gs := by
    induction u generalizing v with
    | nil => simp [stages,e]
    | cons x u ih =>
      rw [stages,List.map_cons,List.cons_append,answers,←stages,List.cons_append]
      have h := ih (v++[x])
      rw [List.append_assoc] at h
      exact congrArg (List.cons _) h
  exact f [] u

def program (z : Ends) (u : Word) (gs : List Gate) :=
  (machine z [] (stages u gs) false).ones

def install (z : Ends) (u : Word) (gs : List Gate) := load (labels (program z u gs))

def operand (i : Nat) (b : Bool) := node i (literal b)
def fields (i : Nat) : Word → Tape
  | [] => []
  | x::u => fields (i+1) u ++ operand i x

theorem fields.ok (i : Nat) (u : Word) : bank i [] (u.map literal)=fields i u := by
  induction u generalizing i with
  | nil => rfl
  | cons x u ih => rw [List.map_cons,bank,fields,ih];rfl

theorem layout (z : Ends) (u : Word) (gs : List Gate) :
    program z u gs=control z (u.length+gs.length)++
      bank u.length [] (gs.map lift)++fields 0 u := by
  rw [program,machine,stages.size,stages,bank.join,fields.ok,
    List.length_map,Nat.zero_add,List.append_assoc]

theorem sameWidth (z : Ends) (u v : Word) (gs hs : List Gate)
    (l : u.length=v.length) (g : gs.length=hs.length) :
    (install z u gs).length=(install z v hs).length := by
  have f (w : Tape) : (labels w).length=6*w.length := by
    induction w with
    | nil => rfl
    | cons r w ih =>
      rw [labels,List.flatMap_cons,←labels,List.length_append,(label.ok r).1,ih,List.length_cons]
      omega
  have e : (stages u gs).length=(stages v hs).length := by rw [stages.size,stages.size,l,g]
  simp only [install,load.length,f,program,machine,List.length_append,e,
    bank.width 0 [] [] _ _ e]

theorem loaded (z : Ends) (u : Word) (gs : List Gate) :
    turns (scan 0 (install z u gs)) 2=machine z [] (stages u gs) false := by
  rw [install,transduction,Action.labels.ready]
  rfl

def steps (u : Word) (gs : List Gate) := 2+5*(u.length+gs.length+1)
def outcome (u : Word) (gs : List Gate) := (false::result u gs).getLast?.getD false

theorem execute (z : Ends) (u : Word) (gs : List Gate) :
    turns (scan 0 (install z u gs)) (steps u gs)=z.pick (outcome u gs) := by
  rw [steps,turns.add,loaded,←stages.size,evaluate,List.nil_append,stages.eval]
  rfl

theorem complete (z : Ends) (u : Word) (gs : List Gate) :
    read (install z u gs) (stamp (install z u gs) (steps u gs))=z.pick (outcome u gs) := by
  rw [exact,execute]

theorem equivalent (z : Ends) (u : Word) (gs : List Gate) :
    (∃t,line source (install z u gs) t=[]) ↔ drains (z.pick (outcome u gs)) := by
  rw [halt,Depth.drop _ (steps u gs),execute]

end Rule30.ForwardLoom.Bobbin.Fifo.Exact
