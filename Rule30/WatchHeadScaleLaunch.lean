import Rule30.WatchHeadScaleSeed

/-!
One tick sends NOR of the updated A and B parities. A one occurs
within eleven sites of this launch even when NOR is zero. This
bounds the signal delay on the right in the opposite ordering.
-/
namespace Rule30.HeadScale
open HeadRates (Bits)
open Packet (Has evolve)
open Plan.Packed (join)
open HeadCascade (nor)
open HeadCompare (replace)

structure Mouth (v : Row) (j : Int) (b : Bits) : Prop where
  guard : v (j-1)=true
  group : Has v j 26 b.word

namespace Mouth
variable {v : Row} {j : Int} {b : Bits}

private theorem frame (h : Mouth v j b) :
    Has (step v) j 11 (evolve (join 1 1 1 b.word) 1) := by
  have a : Has v (j-1) 1 1 := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,h.guard]
    rfl
  have u : Has v (j-1+↑(1:Nat)) 26 b.word := by
    rw [show j-1+↑(1:Nat)=j by omega]
    exact h.group
  have z := (a.append u).after 1 (m:=11) (by decide)
  rw [show j-1+↑(1:Nat)=j by omega] at z
  exact z

theorem send (h : Mouth v j b) : step v j=nor b.x b.y := by
  have a : ∀ x y q r s : Bool,
      (evolve (join 1 1 1 (Bits.mk x y q r s).word) 1).testBit 0=nor x y := by
    decide +kernel
  have z := h.frame 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at z
  exact z.symm.trans (a b.x b.y b.q b.r b.s)

theorem beacon (h : Mouth v j b) : ∃ i : Nat, i≤10 ∧ step v (j+↑i)=true := by
  have a : ∀ x y q r s : Bool, ¬ ∀ i : Fin 11,
      (evolve (join 1 1 1 (Bits.mk x y q r s).word) 1).testBit i.val=false := by
    decide +kernel
  obtain ⟨i,g⟩ := Classical.not_forall.mp (a b.x b.y b.q b.r b.s)
  refine ⟨i.val,by omega,?_⟩
  rw [←h.frame _ i.isLt]
  simpa using g

theorem edit (h : Mouth v j b) (x y : Bool) :
    Mouth (replace v (j-1) x y) j {b with x:=x,y:=y} := by
  have a : ∀ u w q r s x y : Bool, ∀ i : Fin 26,
      (Bits.mk x y q r s).word.testBit i.val =
      if i.val=0 then x else if i.val=1 then y
      else (Bits.mk u w q r s).word.testBit i.val := by decide +kernel
  constructor
  · rw [replace,if_neg (by omega),if_neg (by omega),h.guard]
  intro i hi
  rw [replace]
  simp only [show j+↑i=j-1+1 ↔ i=0 by omega,show j+↑i=j-1+2 ↔ i=1 by omega]
  rw [←h.group _ hi]
  exact a b.x b.y b.q b.r b.s x y ⟨i,hi⟩

end Mouth

theorem Input.mouth (c : Input) :
    Mouth (run c.seed 1472) c.source (c.state.visit 2).bits := by
  refine ⟨c.guard,?_⟩
  intro i hi
  have u := (c.running 2).group i hi
  rw [HeadRates.shift,c.ports.2,show -26+↑i+(c.source+26)=c.source+↑i by omega] at u
  exact u

end Rule30.HeadScale
