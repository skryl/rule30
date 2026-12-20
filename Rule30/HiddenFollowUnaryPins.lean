import Rule30.HiddenFollowUnaryTrajectory

/-!
The opcode at any index is identified by the same four nearby
cells of its own slot. The clock correction depends only on
the index modulo 17.
-/
namespace Rule30.HiddenFollow.Phase.Unary
open HiddenTile

def code (a : Op) (n : Nat) := (body a (16+32*n) >>> 3237)%16
def address (n : Nat) : Int := -3483-4983*↑n

set_option maxRecDepth 6000
set_option exponentiation.threshold 3900

set_option maxHeartbeats 20000000 in
theorem distinct (a b : Op) : ∀ n : Fin 17, code a n.val=code b n.val → a=b := by
  cases a <;> cases b <;> decide +kernel

theorem repeats (a : Op) (n : Nat) : code a n=code a (n%17) := by
  rw [code,code,body,body,show (16+32*n)%34=(16+32*(n%17))%34 by omega]

theorem pins (a b c : Bool) (v : Program) (n : Nat) :
    Strip (load a b c v) (address n) 4 (code (v n) n) := by
  have z := (installed a b c v n).1
  intro i l
  have e := z (3237+i) (by omega)
  rw [show (-2931:Int)-4983*↑n-3789+↑(3237+i:Nat)=address n+↑i by unfold address;omega] at e
  rw [e,code,show 16=2^4 by decide,Nat.testBit_mod_two_pow,decide_eq_true l,
    Bool.true_and,Nat.testBit_shiftRight]

theorem decode (a b c : Bool) (v : Program) (n : Nat) (q : Op) :
    Strip (load a b c v) (address n) 4 (code q n) ↔ q=v n := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ pins a b c v n⟩
  apply distinct _ _ ⟨n%17,by omega⟩
  dsimp only
  rw [←repeats q n,←repeats]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<4
  · rw [←h i l,←pins a b c v n i l]
  rw [code,code,show 16=2^4 by decide,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  simp [l]

end Rule30.HiddenFollow.Phase.Unary
