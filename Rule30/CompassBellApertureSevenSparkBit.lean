import Rule30.CompassBellApertureSevenSparkRail

/-!
The western transient of Harbor at phase 11 differs from the
translated phase-3 clock in exactly the bit at site zero.
-/
namespace Rule30.Watched.Control.Seven.Edge.Spark
open FeedRail

def sample : Nat := 0x5553f303533359b3a9e9e2cc70ba26150e9a
def east (y : Nat) := Motion.prepend 143 sample y
def rest (i : Nat) := Harbor.rail 3 (i+143)

theorem layout : Harbor.rail 3=insert 143 sample rest := by
  have u : ∀ j : Fin 143,Harbor.rail 3 j.val=sample.testBit (143-1-j.val) := by
    decide +kernel
  funext i
  rw [FeedRail.insert]
  split
  · exact u ⟨_,by assumption⟩
  rw [rest,show i-143+143=i by omega]

theorem whole (y : Nat) : wall 3 y=build rest (east y) := by
  rw [wall,layout]
  exact place rest (Motion.bottom _ _ _) (Motion.trim _ _ _)

theorem diff (i : Nat) (h : 0<i) : rest i=Harbor.rail 11 i := by
  by_cases v : 5≤i
  · rw [rest,←Harbor.period 3]
    exact congrArg Prod.fst (Harbor.skew 11 i v)
  have k : ∀ j : Fin 5,0<j.val → rest j.val=Harbor.rail 11 j.val := by decide +kernel
  exact k ⟨_,by omega⟩ h

theorem edited (y : Nat) : flip (wall 3 y) 0=build (Harbor.rail 11) (east y) := by
  rw [whole]
  funext i
  by_cases h : i=0
  · subst i
    rw [flip,if_pos rfl,Control.center,Control.center]
    decide +kernel
  rw [flip,if_neg h,build,build]
  split
  · exact diff _ (by omega)
  rfl

theorem initial16 (y : Nat) : Match (east y) 0xe9a 16 := by
  have f : ∀ i : Fin 16,sample.testBit i.val=(0xe9a:Nat).testBit i.val := by decide +kernel
  intro i h
  exact (Motion.bottom 143 sample y i (by omega)).trans (f ⟨_,h⟩)

end Rule30.Watched.Control.Seven.Edge.Spark
