import Rule30.GridWireContinuation

/-!
Where the feedback travels. With a high eastern selector, the next
western bit determines whether the old result acts through the west
or the east neighbor. Both routes occur on the unmodified carrier.
-/
namespace Rule30.Grid.Wire.Head
open DelayWord (replace)

def bridge (x : Row) (i : Int) := if x (i-1) then i+1 else i-1

/-- When the west input is high, the next center is low, so the
new east bit controls the final XOR. If the west input is low, the
next center is high and that same east bit is masked. -/
theorem path {x : Row} {i : Int} (h : x (i+1)=true) :
    step x i= !x (i-1) ∧ step x (i+1)= !x i ∧
      step x (i-1)=(x (i-2) ^^ (x (i-1) || x i)) := by
  simp only [step,Int.sub_add_cancel,Int.add_sub_cancel,localRule,h,
    Bool.or_true,Bool.true_or,Bool.xor_true,show i-1-1=i-2 by omega,true_and]

/-- A change at the generated result reverses the intermediate
bit on whichever path carries the dependency. -/
theorem through {x : Row} {i : Int} (h : x (i+1)=true) :
    step (replace x i (!x i)) (bridge x i)= !step x (bridge x i) := by
  have g : replace x i (!x i) (i+1)=true := by rw [replace,if_neg (by omega),h]
  have a := path h
  have b := path g
  rw [bridge]
  split
  · rw [a.2.1,b.2.1,replace,if_pos rfl]
  next e =>
    have d : x (i-1)=false := Bool.eq_false_iff.mpr e
    rw [a.2.2,b.2.2,replace,if_neg (by omega),replace,if_neg (by omega),replace,if_pos rfl,d]
    exact (show ∀ u v : Bool,(u ^^ (false || !v))= !(u ^^ (false || v)) by decide) _ _

/-- Changing only the selected intermediate cell switches the
final output. No edits are part of the actual dynamics. -/
theorem through_result {x : Row} {i : Int} (h : x (i+1)=true) :
    let k := bridge x i
    step (replace (step x) k (!step x k)) i= !run x 2 i := by
  dsimp only
  change localRule _ _ _= !localRule (step x (i-1)) (step x i) (step x (i+1))
  have p := (path h).1
  cases e : x (i-1) with
  | false =>
    have q : bridge x i=i-1 := by rw [bridge,e,if_neg (by decide)]
    rw [q]
    simp (disch := omega) only [replace,if_neg,if_pos,ite_true]
    exact (show ∀ a b c : Bool,localRule (!a) b c= !localRule a b c by decide) _ _ _
  | true =>
    have q : bridge x i=i+1 := by rw [bridge,e,if_pos rfl]
    rw [q]
    simp (disch := omega) only [replace,if_neg,if_pos,ite_true,p,e]
    exact (show ∀ a b : Bool,localRule a (!true) (!b)= !localRule a (!true) b by decide) _ _

theorem carrier (t : Nat) :
    let x := run (Beat.clock 0) t
    (lag x 1=1 ↔ t%4<2) ∧
    (lag x 1=2 ∧ bridge x 1=0 ↔ t%4=2) ∧
    (lag x 1=2 ∧ bridge x 1=2 ↔ t%4=3) := by
  have f : ∀ u : Fin 4,
      let x := Beat.clock u.val
      (lag x 1=1 ↔ u.val<2) ∧
      (lag x 1=2 ∧ bridge x 1=0 ↔ u.val=2) ∧
      (lag x 1=2 ∧ bridge x 1=2 ↔ u.val=3) := by decide
  dsimp only
  rw [Beat.runs]
  have q := f ⟨t%4,by omega⟩
  have g : Beat.clock (t%4)=Beat.clock t := by funext i;rw [Beat.clock,Beat.clock,Nat.mod_mod]
  simpa only [g] using q

end Rule30.Grid.Wire.Head
