import Rule30.LampStopQuintCode

/-!
A fourth instruction joins the three permutations. It sends just
state 3 to state 1, leaving the other four states unchanged.
-/
namespace Rule30.LampStop.Quint.Merge

inductive Op
  | perm (a : Act)
  | erase
  deriving DecidableEq, Repr

def Op.apply : Op → State → State
  | .perm a => a.apply
  | .erase => fun s => if s=3 then 1 else s

def eval : List Op → State → State
  | [], s => s
  | a :: v, s => eval v (a.apply s)

theorem eval_append (v w : List Op) (s : State) :
    eval (v ++ w) s=eval w (eval v s) := by
  induction v generalizing s with
  | nil => rfl
  | cons a v ih => rw [List.cons_append,eval,eval,ih]

theorem eval_perm (v : List Act) (s : State) :
    eval (v.map Op.perm) s=Quint.eval v s := by
  induction v generalizing s with
  | nil => rfl
  | cons a v ih => rw [List.map_cons,eval,Quint.eval,ih];rfl

end Rule30.LampStop.Quint.Merge
