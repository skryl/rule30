import Rule30.CompassQueueFlareRetryTags

/-! A separate comparison for each of the three active
positions. Both tags stay absent forever after vetoing the
generated head or its writer. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Tag
open Watched.Control.Motion.Vault.Ray (walk)
open Fast (Top)
open Ruler (frame)

theorem changed {x : Row} {r : Int} {z : Nat} (h : Top x r z) (t e : Nat) :
    Top (Copy.flip (run x t) (r+↑t+↑e)) (r+↑t) (walk z t ^^^ 2^e) := by
  intro i
  have w := h.run t i
  rw [frame,show r+↑i+↑t=r+↑t+↑i by omega] at w
  rw [Copy.flip,Nat.testBit_xor,Nat.testBit_two_pow,w]
  split
  · rename_i q
    rw [decide_eq_true (by omega),Bool.xor_true]
  rename_i q
  rw [decide_eq_false (by omega),Bool.xor_false]

def quiet (x : Row) (r : Int) := ∀ t : Nat,¬fires (run x t) (r+↑t)

theorem reject {x : Row} {r : Int} {z m : Nat} (h : Top x r z)
    (p : 0<m) (q : check false false z (1024*m) z 0=true) : quiet x r := by
  intro t
  change ¬((track x r t).1 || (track x r t).2)=true
  rw [sample h,traces p q]
  simp [expected]

def childCut := walk (ordinary false true) 790 ^^^ 2^3
def middleCut := walk (ordinary false true) 6 ^^^ 2^10
def initialCut := walk (ordinary true false) 0 ^^^ 2^21

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem childCheck : check false false childCut (1024*1) childCut 0=true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 4000000 in
theorem middleCheck : check false false middleCut (1024*2) middleCut 0=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6500000 in
theorem initialCheck : check false false initialCut (1024*4) initialCut 0=true := by decide +kernel

variable (n : Nat)

set_option maxRecDepth 5000 in
theorem lastVeto : quiet (edit n) (site n+11+790) := by
  have z := changed ((top n false true).higher 11) 790 3
  rw [show site n+↑(11:Nat)+↑(790:Nat)+↑(3:Nat)=pin n by unfold pin;omega] at z
  exact reject (m:=1) (z:=childCut) z (by decide) childCheck

theorem writerVeto :
    quiet (Copy.flip (run (board n false true) 6) (site n+27)) (site n+11+6) := by
  have z := changed ((top n false true).higher 11) 6 10
  rw [show site n+↑(11:Nat)+↑(6:Nat)+↑(10:Nat)=site n+27 by omega] at z
  exact reject (m:=2) (z:=middleCut) z (by decide) middleCheck

theorem firstVeto : quiet (Copy.flip (board n true false) (site n+32)) (site n+11) := by
  have z := changed ((top n true false).higher 11) 0 21
  rw [run,Int.natCast_zero,Int.add_zero,show site n+↑(11:Nat)+↑(21:Nat)=site n+32 by omega] at z
  exact reject (m:=4) (z:=initialCut) z (by decide) initialCheck

theorem both (t : Nat) : fires
    (run (Copy.flip (board n true true) (site n+32)) t) (site n+11+↑t) ↔ t%1024=790 := by
  rw [retry,alarm]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Tag
