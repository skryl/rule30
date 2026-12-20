import Rule30.BobbinLogicReturnSubstRampData

/-! Neither of the two stream rewrites loses data. Reading from the
right, the final symbol of each codeword determines the bit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Data
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def backwards (b : Bool) (w : Word) := w.flatMap fun i => (rewrite b i).reverse

theorem reverse (b : Bool) (w : Word) :
    (field b w).reverse=backwards b w.reverse := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change (rewrite b i ++ field b w).reverse=_
    rw [List.reverse_append,ih,List.reverse_cons]
    simp [backwards,List.flatMap_append]

theorem faithful (b : Bool) {u v : Word} (h : backwards b u=backwards b v) : u=v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons j v => cases b <;> cases j <;> contradiction
  | cons i u ih =>
    cases v with
    | nil => cases b <;> cases i <;> contradiction
    | cons j v =>
      change (rewrite b i).reverse ++ backwards b u =
          (rewrite b j).reverse ++ backwards b v at h
      have ij : i=j := by
        have first := congrArg List.head? h
        cases b <;> cases i <;> cases j <;> first | rfl | (simp [rewrite] at first)
      subst j
      exact congrArg (List.cons i) (ih (List.append_cancel_left h))

theorem injective (b : Bool) {u v : Word} (h : field b u=field b v) : u=v := by
  have a := congrArg List.reverse h
  rw [reverse,reverse] at a
  simpa using congrArg List.reverse (faithful b a)

theorem recover (b : Bool) (f : Bool → Tape) {u v : Word}
    (h : f b ++ field b u=f b ++ field b v) : u=v :=
  injective b (List.append_cancel_left h)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Data
