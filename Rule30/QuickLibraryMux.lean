import Rule30.QuickLibraryLiteral
import Rule30.QuickLibraryBridge0
import Rule30.QuickLibraryBridge1
import Rule30.QuickLibraryBridge2
import Rule30.QuickLibraryBridge3
import Rule30.QuickLibraryBridge4
import Rule30.QuickLibraryBridge5
import Rule30.QuickLibraryBridge6
import Rule30.QuickLibraryBridge7
import Rule30.QuickLibraryBridge8
import Rule30.QuickLibraryBridge9

/-!
All sixteen maps use the same pulse detector and the same time
budget of 103 ticks. The initial selector is the complement of
the first data bit, so the input table is reindexed once.
-/
namespace Rule30.Quick.Seven.Library

def board : Nat → Wire
  | 0 => setup bridge0 12 false 2
  | 1 => setup bridge1 4 false 4
  | 2 => setup bridge1 19 false 0
  | 3 => setup bridge2 8 false 2
  | 4 => setup bridge3 3 false 2
  | 5 => setup bridge4 2 false 3
  | 6 => setup bridge5 0 false 4
  | 7 => setup bridge6 0 false 4
  | 8 => setup bridge6 0 true 1
  | 9 => setup bridge5 0 true 1
  | 10 => setup bridge4 2 true 0
  | 11 => setup bridge6 15 false 0
  | 12 => setup bridge7 6 false 3
  | 13 => setup bridge8 10 false 2
  | 14 => setup bridge1 4 true 1
  | 15 => setup bridge9 8 false 3
  | _ => empty

private theorem select {a : Wire} {g : Nat} (h : Gate a g) (w : Nat) (q : Bool) (e : Nat)
    (f : Nat) (h1 : ∀ m v, flip e (pick g m (flip w v))=pick f m v) :
    Gate (setup a w q e) f := by
  intro m v
  rw [←h1]
  exact wired h w q e m v

theorem gates (g : Nat) (l : g<16) : Gate (board g) g := by
  rcases g with _|g
  · exact select Bridge0.proof 12 false 2 0 (by decide +kernel)
  rcases g with _|g
  · exact select Bridge1.proof 4 false 4 1 (by decide +kernel)
  rcases g with _|g
  · exact select Bridge1.proof 19 false 0 2 (by decide +kernel)
  rcases g with _|g
  · exact select Bridge2.proof 8 false 2 3 (by decide +kernel)
  rcases g with _|g
  · exact select Bridge3.proof 3 false 2 4 (by decide +kernel)
  rcases g with _|g
  · exact select Bridge4.proof 2 false 3 5 (by decide +kernel)
  rcases g with _|g
  · exact select Bridge5.proof 0 false 4 6 (by decide +kernel)
  rcases g with _|g
  · exact select Bridge6.proof 0 false 4 7 (by decide +kernel)
  rcases g with _|g
  · exact select Bridge6.proof 0 true 1 8 (by decide +kernel)
  rcases g with _|g
  · exact select Bridge5.proof 0 true 1 9 (by decide +kernel)
  rcases g with _|g
  · exact select Bridge4.proof 2 true 0 10 (by decide +kernel)
  rcases g with _|g
  · exact select Bridge6.proof 15 false 0 11 (by decide +kernel)
  rcases g with _|g
  · exact select Bridge7.proof 6 false 3 12 (by decide +kernel)
  rcases g with _|g
  · exact select Bridge8.proof 10 false 2 13 (by decide +kernel)
  rcases g with _|g
  · exact select Bridge1.proof 4 true 1 14 (by decide +kernel)
  rcases g with _|g
  · exact select Bridge9.proof 8 false 3 15 (by decide +kernel)
  omega

def matrix (f : Fin 16) := f.val/4+4*(f.val%4)
def logic (f : Fin 16) (a b : Bool) := pick f.val a b

theorem evaluate (f : Fin 16) (a b : Bool) :
    Sends (board (matrix f)) (slot (!a) b) (target (logic f a b)) := by
  have q : pick (matrix f) (!a) b=logic f a b :=
    (show ∀ f : Fin 16, ∀ a b, pick (matrix f) (!a) b=logic f a b by decide +kernel) f a b
  rw [←q]
  exact gates _ (by unfold matrix;omega) _ _

theorem duration : ∀ f : Fin 16, (board (matrix f)).time=103 := by
  decide +kernel

end Rule30.Quick.Seven.Library
