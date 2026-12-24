import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineLoop

/-!
Accelerate the two-counter residue machine with an inert factor seven.
A fixed subtractive bias keeps the nonhalting corrections positive.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Spine
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)

open Two.Ray (Label Table)
variable {m F : Nat}

def lifted (q : Label m) (f b : Nat) := Two.Residue.line q (7*f) (7*b+14*f-12)

def order (r : Nat) : Two.Instr (Label m) → Option Two.Residue.Line
  | .incX q => some (lifted q 12 (2*r))
  | .incY q => some (lifted q 18 (3*r))
  | .decX n z =>
    if r%2=0 then some (lifted n 3 (r/2)) else some (lifted z 6 r)
  | .decY n z =>
    if r%3=0 then some (lifted n 2 (r/3)) else some (lifted z 6 r)
  | .halt => none

def compile (u : Table m) : Machine where
  d := Two.Residue.radix m
  pos := by unfold Two.Residue.radix;omega
  rows i := order (i.val/(m+1)) (u (Two.Residue.read m i.val))

def clean (F : Nat) := 13≤F ∧ F%6=1
def value (F x y : Nat) := F*Two.Prime.pack x y-12
def encode (F : Nat) (c : Two.Ray.State m) := Two.Residue.write c.pc (value F c.x c.y)

theorem multiply (h : clean F) : clean (7*F) := by unfold clean at *;omega

theorem raw (u : Table m) (q : Label m) (n : Nat) :
    (compile u).lookup (Two.Residue.write q n)=order (n%6) (u q) := by
  simp only [Machine.lookup,compile,(Two.Residue.split q n).1,
    (Two.Residue.fields q (n%6)).1,(Two.Residue.fields q (n%6)).2]

theorem test (u : Table m) (F : Nat) (c : Two.Ray.State m) :
    (compile u).done (encode F c) ↔ Two.stopped u c := by
  rw [Machine.done,encode,raw,Two.stopped]
  cases u c.pc <;> simp [order] <;> split <;> simp

theorem lower (h : clean F) (x y : Nat) :
    value F x y+12=F*Two.Prime.pack x y := by
  have p : 0<Two.Prime.pack x y :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have := Nat.le_mul_of_pos_right F p
  have := h.1
  rw [value,Nat.sub_add_cancel (by omega)]

theorem residues (h : clean F) (x y : Nat) :
    (value F x y%6%2=0 ↔ x≠0) ∧ (value F x y%6%3=0 ↔ y≠0) := by
  have l := lower h x y
  have r := h.2
  let n := Two.Prime.pack x y
  have a : F*n%2=n%2 := by
    rw [Nat.mul_mod,show F%2=1 by omega,Nat.one_mul,Nat.mod_mod]
  have b : F*n%3=n%3 := by
    rw [Nat.mul_mod,show F%3=1 by omega,Nat.one_mul,Nat.mod_mod]
  rw [←Two.Prime.testX x y,←Two.Prime.testY x y]
  unfold n at *
  omega

end Spine

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
