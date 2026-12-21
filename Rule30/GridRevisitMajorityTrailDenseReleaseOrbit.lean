import Rule30.GridRevisitMajorityTrailDenseRelease
import Rule30.RingPhysical

/-!
Two literal sites feed the repeated nine-bit register. Its first generated bit is reused, and the second result releases a marker to another program. The original register continues on the same 128-tick clock.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail.Release
open Dense.Nine
set_option maxHeartbeats 13000000

def word (a b : Bool) : Dense.Nine.Word :=
  ⟨(0x55+a.toNat*128+b.toNat*256)%512,Nat.mod_lt _ (by decide)⟩

def input (a b : Bool) (s : Tape) := RingScan.row (seed a b s)
def origin (a b : Bool) (s : Tape) : Row := fun i=>input a b s (i-29)

theorem packed : ∀a b : Bool,∀i : Fin 30,
    (head a b).testBit (29-i.val)=Dense.Nine.row (word a b) i.val := by
  decide +kernel

theorem hasRegister (a b : Bool) (s : Tape) : Dense.Nine.Holds (origin a b s) (word a b) := by
  intro i l
  rw [origin,input,RingScan.row]
  split
  · exact (narrow _ (.inr (by omega))).symm
  let j : Fin 30:=⟨i.toNat,by omega⟩
  have u : (-(i-29)).toNat=0+(29-j.val) := by dsimp [j];omega
  rw [u,loaded _ _ _ _ (by omega),packed a b j]
  exact congrArg _ (Int.toNat_of_nonneg l)

theorem raw (a b : Bool) (s : Tape) :
    input a b s (-22)=a ∧ input a b s (-21)=b := by
  have g : (head a b).testBit 22=a ∧ (head a b).testBit 21=b := by
    cases a <;> cases b <;> decide
  exact ⟨((loaded a b s) 22 (by decide)).trans g.1,((loaded a b s) 21 (by decide)).trans g.2⟩

theorem same (a b c d : Bool) (s : Tape) (i : Int) (u : i≠ -22) (v : i≠ -21) :
    input a b s i=input c d s i := by
  have eq (p q r z : Bool) (k : Fin 386) :
      k.val≠22 → k.val≠21 → (head p q).testBit k.val=(head r z).testBit k.val := by
    decide +revert +kernel
  rw [input,input,RingScan.row,RingScan.row]
  split
  · rfl
  rw [seed,seed,Rec.concat,Rec.concat]
  split
  · exact eq a b c d ⟨(-i).toNat,by assumption⟩ (by dsimp;omega) (by dsimp;omega)
  rfl

theorem raw_gates (a b : Bool) (s : Tape) :
    Rule30.run (input a b s) 128 105=a ∧
    Rule30.run (input a b s) 256 232=(!b && !a) := by
  have z:=gate a b a s
  have e : firstEdit (seed a b s) a=steps (seed a b s) 128 :=
    congrArg (replace (steps (seed a b s) 128) 23) z.1.symm |>.trans (nop _ _)
  rw [e,←steps_add] at z
  simp only [←run_eq,atTime,Cascade.frame,Int.zero_add] at z
  exact z

theorem combined (a b : Bool) (s : Tape) :
    (∀k : Nat,Dense.Nine.Holds (Ruler.frame (origin a b s) (128*k)) (repeatMap (word a b) k)) ∧
    (∀k : Nat,Dense.Nine.Holds (Ruler.frame (origin a b s) (4096*k)) (word a b)) ∧
    served (seed a b s) s 523 613 (!b && !a) :=
  ⟨(hasRegister a b s).run,(hasRegister a b s).returns,drive a b s⟩

end Trail.Release

end Rule30.Grid.Revisit.Majority
