import Rule30.GridRevisitVisitQuadPulseTrace

/-!
The seven horizontal transfers operate on one fixed 72-bit header. The status bit B is the only differing raw site of that header, at offset 38.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Route
def header (b : Bool) := repr b false true false ||| (0xf1477be <<< 42)

variable {x : Tape} {n m l w : Nat} {a t : Trace} {b h : Bool}

private theorem shift (hn : 2≤n) (q : Window x n 72 (header b).testBit)
    (f : Future x (n+m) a) (u : examine l w [] a t=true) (e : 4≤a.length)
    (r : m+(l+2)≤72)
    (s : ∀j : Fin (l+2),(header b).testBit (m+j.val)=w.testBit j.val) :
    Future x (n+m+(l+2)) t := by
  have g : Window x (n+m) (l+2) w.testBit := by
    intro j k
    rw [Nat.add_assoc,q _ (by omega)]
    exact s ⟨j,k⟩
  rw [past_irrelevant e _ _ _ (trace x (n+m) 4)] at u
  exact examine_ok (by omega) g rfl f u

theorem future (hn : 2≤n) (q : Window x n 72 (header b).testBit)
    (f : Future x n (edge h)) : Future x (n+72) (prior.reverse ++ mark h b) := by
  have a := shift (m:=0) hn q f (check1 h) (by cases h <;> decide) (by decide)
    (by cases b <;> decide +kernel)
  have d := shift (m:=6) hn q a (check2 h) (by cases h <;> decide) (by decide)
    (by cases b <;> decide +kernel)
  have g := shift (m:=18) hn q d (check3 h) (by cases h <;> decide) (by decide)
    (by cases b <;> decide +kernel)
  have u := shift (m:=30) hn q g (check4 h b) (by cases h <;> decide) (by decide)
    (by cases b <;> decide +kernel)
  have v := shift (m:=42) hn q u (check5 h b) (by cases h <;> cases b <;> decide) (by decide)
    (by cases b <;> decide +kernel)
  have w := shift (m:=54) hn q v (check6 h b) (by cases h <;> cases b <;> decide) (by decide)
    (by cases b <;> decide +kernel)
  exact shift (m:=66) hn q w (check7 h b) (by cases h <;> cases b <;> decide) (by decide)
    (by cases b <;> decide +kernel)

theorem front (q : Window x n 72 (header b).testBit) :
    Low (drop x n) (repr b false true false) := by
  have f (b : Bool) : ∀j : Fin 42,(header b).testBit j.val=
      (repr b false true false).testBit j.val := by cases b <;> decide +kernel
  exact fun j l => (q j (by omega)).trans (f b ⟨j,l⟩)

end Quad.Pulse.Route

end Rule30.Grid.Revisit.Visit
