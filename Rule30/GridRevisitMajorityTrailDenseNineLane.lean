import Rule30.GridRevisitMajorityTrailDenseNineCheck

/-!
Relate each packed lane to the corresponding physical row, including both eastern guards and every tick of the blank test.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Dense
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option Elab.async false
variable {x y z : Row} {j i : Int} {n d k p t : Nat}

namespace Nine

variable {w : Nat} {a : Word}

structure Lane (w : Nat) (a : Word) (x : Row) : Prop where
  bits : ∀j : Nat,j<32 → w.testBit (32*a.val+j)=x j
  east : ∀i : Int,30≤i → x i=false

theorem read (h : block w a=k) (l : n<32) :
    w.testBit (32*a.val+n)=k.testBit n := by
  have f:=congrArg (fun b : Nat=>b.testBit n) h
  simpa only [block,stride,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true l,Bool.true_and] using f

private theorem shift (w k n : Nat) : (w >>> k).testBit n=w.testBit (n+k) := by
  rw [Nat.testBit_shiftRight,Nat.add_comm]

theorem Lane.tick (h : Lane w a x) : Lane (Nine.tick w) a (frame x 1) := by
  have e (i : Int) (l : 30≤i) : frame x 1 i=false := by
    rw [Sparse.hold (fun u z _=>h.east _ (by omega)),h.east _ l]
  refine ⟨?_,e⟩
  intro j l
  rw [Nine.tick,Nat.testBit_and,read (layout a).2.1 l,Nat.testBit_two_pow_sub_one]
  by_cases u : j<30
  · rw [decide_eq_true u,Bool.and_true,Nat.testBit_xor,Nat.testBit_or,shift,
      shift,Nat.add_assoc,Nat.add_assoc,h.bits _ l,h.bits _ (by omega),
      h.bits _ (by omega),Sparse.next,Ruler.origin]
    simp
  rw [decide_eq_false u,Bool.and_false,e _ (by omega)]

theorem clear_at (h : Lane w a x) :
    (clear w).testBit (32*a.val)=true ↔ Empty x 4 := by
  have b (r : Nat) (l : r<9) : w.testBit (32*a.val+r)=x r := h.bits _ (by omega)
  have g : w.testBit (32*a.val)=x 0 := by simpa using b 0 (by decide)
  simp only [clear,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,shift,
    (layout a).2.2,Bool.and_true,Bool.xor_true,Bool.not_eq_true',Bool.or_eq_false_iff,
    Nat.add_assoc,g]
  constructor
  · intro p
    unfold Empty
    intro i l r
    rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8) with
      e|e|e|e|e|e|e|e|e <;> subst i <;>
      simp only [b 1 (by decide),b 2 (by decide),b 3 (by decide),b 4 (by decide),
        b 5 (by decide),b 6 (by decide),b 7 (by decide),b 8 (by decide)] at p <;> simp_all
  intro p
  have t (r : Nat) (l : r<9) : w.testBit (32*a.val+r)=false := (b _ l).trans (p _ (by omega) (by omega))
  simp [p 0 (by decide) (by decide),t 1 (by decide),t 2 (by decide),t 3 (by decide),
    t 4 (by decide),t 5 (by decide),t 6 (by decide),t 7 (by decide),t 8 (by decide)]

end Nine

end Rule30.Grid.Revisit.Majority.Trail.Dense
