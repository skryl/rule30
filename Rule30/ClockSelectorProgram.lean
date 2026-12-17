import Rule30.ClockSelectorSwitch
import Rule30.ForwardLoomWeaveScore

/-!
One placement handles every finite script of tests and turns.
There is no call to the evaluator, score or arrival date in the placement.
-/
namespace Rule30.ClockSelector
open ForwardLoom.Weave (Block Script width state offset duration phase value score program)
open Ruler (frame)

namespace W
export ForwardLoom.Weave (place upper loaded alignment base command triple_size update
  clock wait offset_add read)
end W

def lay (x : Row) (r : Int) (p : Nat) (a c : Bool) : Row := fun i =>
  if r ≤ i then x i
  else if r-392 ≤ i then (field (stamp p a)).testBit (i-(r-392)).toNat
  else if i = r-393 then odd p
  else if i = r-394 then c ^^ half p
  else x i

theorem laid (x : Row) (r : Int) (p : Nat) (a c : Bool) : Loaded (lay x r p a c) r p a c := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [lay, if_neg (by omega), if_pos (by omega),
      show (r-392+↑i-(r-392)).toNat=i by omega]
  · rw [lay, if_neg (by omega), if_neg (by omega), if_pos rfl]
  · rw [lay, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

def board (x : Row) (j : Int) (w : Script) (a c : Bool) :=
  lay (W.place x j (program w)) (j-↑(width (program w))) (17+offset (program w)) a c

def delayBit (w : Script) (v : Bool) :=
  !((value w v ^^ v) ^^ odd (score w v))

theorem phase_sum (w : Script) (v : Bool) :
    (offset (program w) + W.base w)%68 = 34*(value w v ^^ v).toNat := by
  induction w generalizing v with
  | nil => cases v <;> decide
  | cons head w ih =>
    rw [show program (head::w)=W.command head++program w from rfl, W.offset_add,
      value, ForwardLoom.Weave.base]
    have h := ih (W.update head v)
    cases head with
    | none =>
      rw [show offset (W.command none)=32 by rfl,show W.clock none=954 by rfl]
      simp only [ForwardLoom.Weave.update] at h ⊢
      cases e : value w (!v) <;> rw [e] at h <;> cases v <;>
        simp at h ⊢ <;> omega
    | some k =>
      rw [show offset (W.command (some k)) = 91 from (W.triple_size k).2,
        show W.clock (some k)=2969 by rfl]
      simp only [ForwardLoom.Weave.update] at h ⊢
      omega

theorem arrival (w : Script) (v : Bool) :
    (17+offset (program w)+duration (program w) v)%68 =
      phase (value w v) + 34*(delayBit w v).toNat := by
  have f := phase_sum w v
  rw [(W.read w v).2]
  unfold delayBit odd
  cases e : value w v <;> rw [e] at f <;>
    by_cases s : score w v % 2 = 1 <;> simp [s] <;>
    cases v <;> simp [phase,ForwardLoom.Weave.wait] at f ⊢ <;> omega

theorem runs {x : Row} {j : Int} {v : Bool} (h : x (j+957)=v) (w : Script) (a c : Bool) :
    Contact (board x j w a c) (j-↑(width (program w))) (17+offset (program w))
      (duration (program w) v) (value w v) (delayBit w v) := by
  let bs := program w
  have on : ∀ i ≥ j-↑(width bs), board x j w a c i = W.place x j bs i :=
    fun i hi => if_pos hi
  have init := W.loaded x j bs
  have pin : W.place x j bs (j+957) = v := (W.upper x j bs (by omega)).trans h
  refine ⟨?_,?_,arrival w v⟩
  · intro t ht i hi
    rw [Ruler.same on _ _ (by unfold bs; omega)]
    exact init.idle pin ht i hi
  · intro i hi
    rw [Ruler.same on _ _ (by unfold bs; omega), ← (W.read w v).1]
    exact init.arrive pin i hi

theorem program_write {x : Row} {j : Int} {v : Bool} (h : x (j+957)=v)
    (w : Script) (a c : Bool) :
    frame (board x j w a c) (duration (program w) v + 307)
      (j-↑(width (program w))-394) = (c ^^ (if value w v then a else delayBit w v)) :=
  write (laid ..) (runs h w a c)

end Rule30.ClockSelector
