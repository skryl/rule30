import Rule30.ComplexityStrideTwin
import Rule30.ComplexityStrideWide

/-!
The 5,067 western sites maintain their own sixteen-turn clock. The two
remaining cells can be initialized independently. A five-pulse word
from the clock complements this stored bit every sixteen turns.
-/
namespace Rule30.Complexity.Stride
set_option Elab.async false

def trim (v : Frame) (k : Nat) : Frame := fun i => v (i+k)

theorem cut (v : Frame) (k w i : Nat) :
    extend w (trim v k) i=extend (w+k) v (i+k) := by
  unfold extend trim
  simp only [Nat.add_lt_add_iff_right,Nat.add_sub_add_right]

theorem subframe {w k : Nat} {v z : Frame} (h : Turn (w+k) v z)
    (g : guarded (extend w (trim v k))=true) :
    Turn w (trim v k) (trim z k) := by
  refine ⟨g,?_⟩
  intro i l
  change _ = z (i+k)
  rw [←h.image (i+k) (by omega)]
  simp only [advance,cut]
  rw [Nat.add_right_comm i 1 k,Nat.add_right_comm i 2 k,Nat.add_right_comm i 3 k]
  cases i with
  | zero =>
    unfold guarded at g
    rw [cut,cut,cut] at g
    exact (shield _ _ _ _ _ (by simpa [Nat.add_comm 1 k,Nat.add_comm 2 k] using g)).symm
  | succ i =>
    rw [show i+1+k-1=i+1-1+k by omega]

namespace Drive
open Wide Twin

set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8192

def clock (j : Nat) := trim (wide.bits j) 2
def pulse (j : Nat) := Nat.testBit 0x8305 (j%16)

theorem interface (j : Nat) :
    Code (phase j) (clock j 0) (clock j 1) (clock j 2) ∧ clock j 2=pulse j := by
  have h := (by
    unfold Code
    decide +kernel : ∀r : Fin 32,
      Code (phase r.val) (clock r.val 0) (clock r.val 1) (clock r.val 2) ∧
      clock r.val 2=pulse r.val) ⟨j%32,by omega⟩
  have c : clock (j%32)=clock j :=
    congrArg (fun f => trim f 2) (Bank.phase wide j)
  change Code (phase (j%32)) (clock (j%32) 0) (clock (j%32) 1) (clock (j%32) 2) ∧
    clock (j%32) 2=pulse (j%32) at h
  rw [c,show phase (j%32)=phase j by unfold phase; rw [show j%32%2=j%2 by omega],
    show pulse (j%32)=pulse j by unfold pulse; rw [show j%32%16=j%16 by omega]] at h
  exact h

theorem guardedCode (r b c d : Bool) (q : Code r b c d) : (b || (c ^^ d))=true := by
  unfold Code at q
  decide +revert +kernel

theorem turn (j : Nat) : Turn 5067 (clock j) (clock (j+1)) := by
  refine subframe (Bank.sequence cycle (by decide) j) ?_
  rw [openEnd]
  exact guardedCode _ _ _ _ (interface j).1

theorem autonomous {x : Row} {u : Int} (h : loaded x u 5067 (clock 0)) (t : Nat) :
    loaded (run x (2*t)) (u-t) 5067 (clock t) :=
  program turn h t

theorem period (j : Nat) : clock (j+16)=clock j := by
  funext i
  change (wide.word (j+16)).testBit (i+2)=(wide.word j).testBit (i+2)
  rw [opposed,Nat.testBit_xor]
  have f : (if j%2=0 then 2 else 1 : Nat).testBit (i+2)=false := by
    rw [Nat.add_comm i 2,←Nat.testBit_shiftRight]
    split <;> change Nat.testBit 0 i=false <;> simp
  rw [f,Bool.xor_false]

theorem complement (v : Bool) (j : Nat) : sum pulse v (j+16)=(!sum pulse v j) := by
  induction j with
  | zero => cases v <;> decide +kernel
  | succ j ih =>
    rw [show j+1+16=j+16+1 by omega,sum,ih,
      show pulse (j+16)=pulse j by unfold pulse; rw [Nat.add_mod_right]]
    exact (by decide : ∀a b : Bool, ((!a) ^^ b)=(!(a ^^ b))) _ _

theorem linked {x : Row} {u : Int} {v : Bool}
    (h : loaded x (u-2) 5067 (clock 0)) (a : Pair x u false v) (t : Nat) :
    Pair (run x (2*t)) (u-t) (phase t) (sum pulse v t) := by
  have q (j i : Nat) (l : i<3) :
      run x (2*j) (u-j-↑(i+2:Nat))=clock j i := by
    rw [show u-j-↑(i+2:Nat)=u-2-j-↑i by omega,autonomous h j,extend,if_pos (by omega)]
  apply runPair a
  · intro j _
    unfold Ready
    have s := (interface j).1
    rw [←q j 0 (by decide),←q j 1 (by decide),←q j 2 (by decide)] at s
    exact s
  · intro j _
    exact (q j 2 (by decide)).trans (interface j).2

end Drive
end Rule30.Complexity.Stride
