import Rule30.CouplerStripeSelectCodeKeep

/-! At the same handoff read any earlier pair exactly as it
was written. Every previously produced address remains present at
its own site as well. -/
namespace Rule30.WriteChain.Select.Code
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)

def slow (xs : List Record) := buildList 0 xs

def date (xs : List Record) := elapsed (slow xs)

theorem split (xs ys : List Record) :
    slow (xs++ys)=slow xs ++ buildList (date xs) ys := by
  unfold slow date
  simp only [slow,concat,Nat.zero_add]

theorem plus (xs ys : List Record) :
    date (xs++ys)=date xs + elapsed (buildList (date xs) ys) := by
  unfold date
  rw [split,append]
  rfl

theorem instant (xs : List Record) (a : Record) :
    date (xs++[a])=date xs+delay (tag (date xs)) := by
  rw [plus,buildList,buildList,elapsed,elapsed,Nat.add_zero]

def head (xs ys : List Record) := size (buildList (date xs) ys)

theorem preserve (xs ys zs : List Record) (b : Bool) :
    let x := seed (slow (xs++(ys++zs))) b
    Shared (head xs (ys++zs)) (right x (date (xs++ys))) (right x (date xs)) := by
  dsimp only
  rw [plus,split,head,concat]
  exact keep (slow xs) _ _ b (divides _ _ (Nat.le_refl _) ys)

theorem values (d : Nat) (xs : List Record) (b : Bool) :
    value (buildList d xs) b=follow xs b := by
  induction xs generalizing d b with
  | nil => rfl
  | cons a xs ih =>
    rw [buildList,follow]
    exact ih _ _

theorem active (xs : List Record) (a : Record) (ys : List Record) (b : Bool) :
    let x := seed (slow (xs++a::ys)) b
    Action x (date xs) (head (xs++[a]) ys) (tag (date xs)) a (follow xs b) := by
  dsimp only
  rw [head,instant,split,buildList]
  have g := contact (slow xs) (tag (date xs),a)
    (buildList (date xs+delay (tag (date xs))) ys) b
  rw [show value (slow xs) b=follow xs b from values _ _ _] at g
  exact g

theorem saved (xs : List Record) (a : Record) (ys zs : List Record) (b : Bool) :
    let x := seed (slow (xs++a::(ys++zs))) b
    let t := date ((xs++[a])++ys)
    let i := head (xs++[a]) (ys++zs)
    let c := follow xs b
    Command (right x t) i (emit a c) ∧ Window (right x t) i (left a c) (other a c) := by
  dsimp only
  have h := preserve (xs++[a]) ys zs b
  have g := active xs a (ys++zs) b
  dsimp only at h g
  rw [List.append_assoc,List.singleton_append] at h
  have e := g.command
  have w := g.memory
  rw [←instant xs a] at e w
  unfold Command Window
  rw [h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega),
    h _ (by omega),h _ (by omega),h _ (by omega)]
  exact ⟨e,w⟩

end Rule30.WriteChain.Select.Code
