import Rule30.TransitJunctionRun

/-!
The two conditional lower writes are inputs on the very next visit.
This holds off the counting orbit for arbitrary data at D and below.
All three bits may be initialized independently in a finite patch.
-/
namespace Rule30.Transit.Junction
open Ruler Panel

variable {v : Bridge} {y : Row} (n : Nat)

def handlerIn (v : Bridge) (y : Row) := read (frame y (useAt v n)) v.j
def handlerOut (v : Bridge) (y : Row) := read (frame y (reply v n)) v.j

theorem operates (h : v.Ready y) :
    handlerOut n v y=change (handlerIn n v y) := by
  have q := h.lower.computes (lower v) (n+1)
  rw [v.low.2.1,← add,← add] at q
  exact q.trans (changed _)

theorem persists (h : v.Ready y) :
    handlerIn (n+1) v y=handlerOut n v y := by
  have q := h.lower.reloads (lower v) (n+1)
  rw [v.low.2.1,← add,← add] at q
  exact q

theorem independent (h : v.Ready y) :
    handlerIn (n+1) v y=change (handlerIn n v y) :=
  (persists n h).trans (operates n h)

theorem captured (h : v.Ready y) (f : Test) :
    (handlerIn n v y).a=frame y (send v f n) v.j := by
  have a := Matches.polar h (useAt v n)
  have b := Matches.polar h (send v f n)
  have eq : frame v.x (useAt v n) v.j=(output n).d := congrArg Data.a (consumed v n)
  rw [eq,← b,shared_bit] at a
  exact (show ∀ x y z : Bool, (x ^^ z)=(y ^^ z) → x=y by decide) _ _ _ a

theorem free (v : Bridge) (s : Cells) :
    ∃ y, v.Ready y ∧ (∀ k<v.j-3, y k=v.x k) ∧ handlerIn n v y=s.read := by
  exact ⟨fill v.x v.j (useAt v n) s, fun _ u => fill.support _ _ _ _ _ (.inr u),
    fun _ u => fill.support _ _ _ _ _ (.inl u),congrArg Cells.read (fill.value _ _ _ _)⟩

end Rule30.Transit.Junction
