import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteQuadTrace

/-!
The ten transfers use a single header. The western 82 cells are constant and the only variable cells in the eastern 42 are B and C.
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

namespace Quad.Pulse.Full
def header (b c : Bool) := repr b c true false ||| (0xfc6d04f248e4f1c8b3c7 <<< 42)

variable {x : Tape} {n m l w : Nat} {a t : Trace} {b c h : Bool}

private theorem shift (hn : 2≤n) (q : Window x n 124 (header b c).testBit)
    (f : Future x (n+m) a) (u : examine l w [] a t=true) (e : 4≤a.length)
    (r : m+(l+2)≤124)
    (s : ∀j : Fin (l+2),(header b c).testBit (m+j.val)=w.testBit j.val) :
    Future x (n+m+(l+2)) t := by
  have g : Window x (n+m) (l+2) w.testBit := by
    intro j k
    rw [Nat.add_assoc,q _ (by omega)]
    exact s ⟨j,k⟩
  rw [past_irrelevant e _ _ _ (trace x (n+m) 4)] at u
  exact examine_ok (by omega) g rfl f u

theorem future (hn : 2≤n) (q : Window x n 124 (header b c).testBit)
    (f : Future x n (edge h)) : Future x (n+124) (prior.reverse ++ mark (value h b c)) := by
  have a1 := shift (m:=0) hn q f (Route.check1 h) (by cases h <;> decide) (by decide)
    (by cases b <;> cases c <;> decide +kernel)
  have a2 := shift (m:=6) hn q a1 (Route.check2 h) (by cases h <;> decide) (by decide)
    (by cases b <;> cases c <;> decide +kernel)
  have a3 := shift (m:=18) hn q a2 (Route.check3 h) (by cases h <;> decide) (by decide)
    (by cases b <;> cases c <;> decide +kernel)
  have a4 := shift (m:=30) hn q a3 (check4 h b c) (by cases h <;> decide) (by decide)
    (by cases b <;> cases c <;> decide +kernel)
  have a5 := shift (m:=42) hn q a4 (check5 h b c) (by cases h <;> cases b <;> cases c <;> decide) (by decide)
    (by cases b <;> cases c <;> decide +kernel)
  have a6 := shift (m:=56) hn q a5 (check6 h b c) (by cases h <;> cases b <;> cases c <;> decide) (by decide)
    (by cases b <;> cases c <;> decide +kernel)
  have a7 := shift (m:=70) hn q a6 (check7 h b c) (by cases h <;> cases b <;> cases c <;> decide) (by decide)
    (by cases b <;> cases c <;> decide +kernel)
  have a8 := shift (m:=84) hn q a7 (check8 h b c) (by cases h <;> cases b <;> cases c <;> decide) (by decide)
    (by cases b <;> cases c <;> decide +kernel)
  have a9 := shift (m:=98) hn q a8 (check9 h b c) (by cases h <;> cases b <;> cases c <;> decide) (by decide)
    (by cases b <;> cases c <;> decide +kernel)
  exact shift (m:=112) hn q a9 (check10 h b c) (by cases h <;> cases b <;> cases c <;> decide) (by decide)
    (by cases b <;> cases c <;> decide +kernel)

theorem front (q : Window x n 124 (header b c).testBit) :
    Low (drop x n) (repr b c true false) := by
  have f (b c : Bool) : ∀j : Fin 42,(header b c).testBit j.val=
      (repr b c true false).testBit j.val := by cases b <;> cases c <;> decide +kernel
  exact fun j l => (q j (by omega)).trans (f b c ⟨j,l⟩)

end Quad.Pulse.Full

end Rule30.Grid.Revisit.Visit
