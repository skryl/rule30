import Rule30.CompassAlign
import Rule30.CompassTransfer

/-!
Any raw bit beside a suitable left tape creates a zero or a one
in the count encoding with an unrestricted continuation. The bit
also controls which direction the signal takes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port
open Motion (Tape Left)
open Ruler

def arm (w : Tape) := Sensor.receiver (Fork.load (bus w) Fork.script)
def resumed (x : Row) (j : Int) := shift (run x 838) (j-149)

variable {x : Row} {j : Int} {b : Bool} {w : Tape}

open ReturnMemory Reflect Center Center.Cycle Center.Masks Center.Reverse

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem select_ok : ∀ b : Bool, incoming b &&&
    Fork.test (Fork.alternatives b) Fork.script=incoming b := by decide +kernel

private theorem branchWord (h : Center.Cycle.Member x j 13 (Fork.alternatives (!b))) :
    Center.Reverse.word x (j+1) 13=branch b ∨ Center.Reverse.word x (j+1) 13=branch b+4096 := by
  cases b <;> simp only [branch,Bool.not_false,Bool.not_true,Center.Cycle.Member,Fork.alternatives,
    Fork.rightMask,Fork.leftMask,if_true,if_false,Bool.false_eq_true,Nat.testBit_or,
    Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h ⊢ <;> omega

private theorem result (h : Left x j (bus w)) (p : Center.Cycle.Member x j 13 (Fork.alternatives (!b))) :
    tip b (shift x (j-7)) ∧ Left (shift x (j-7)) 7 (bus w) := by
  have e : Left (shift x (j-7)) 7 (bus w) := by
    intro n
    rw [shift,show (7:Int)-n+(j-7)=j-n by omega,h]
  refine ⟨⟨?_,?_⟩,e⟩
  · intro i hi
    have u := e (7-i)
    rw [show (7:Int)-↑(7-i:Nat)=i by omega,bus,if_pos (by omega),show 7-(7-i)=i by omega] at u
    exact u
  intro i hi
  rw [shift,show (8:Int)+i+(j-7)=j+1+i by omega,← Center.word_bit x (j+1) (show i<13 by omega)]
  rcases branchWord p with q|q
  · rw [q]
  have e : ∀ b : Bool, LowEq (branch b+4096) (branch b) 12 := by decide +kernel
  rw [q]
  exact (e b).read _ hi

theorem boot (h : Left x (j-1) (arm w)) :
    Ready (x j).toNat w (resumed x j) := by
  have g := Sensor.raw (j:=j-1) (y:=Fork.load (bus w) Fork.script) h
  rw [Int.sub_add_cancel] at g
  have z := Fork.execute g.left (Motion.restrict g.data (select_ok _))
  have a := result (w:=w) (b:=x j) z.1 z.2
  have m := a.1.sync a.2
  rw [synchronized,move] at m
  change Ready (x j).toNat w
    (shift (shift (frame (run (run x 16) 14) 808) (j-1-12-7-7)) (-930)) at m
  unfold Ruler.frame at m
  rw [← run_add,← run_add] at m
  have e : (shift (shift (fun k => run x (16+14+808) (k+808)) (j-1-12-7-7)) (-930))=
      resumed x j := by
    funext k
    rw [shift,shift,resumed,shift,show 16+14+808=838 by decide]
    congr 1
    omega
  rwa [← e]

theorem boot_test (h : Left x (j-1) (arm w)) (b : Bool) :
    Ready b.toNat w (resumed (applyBit x j b) j) := by
  have e : Left (applyBit x j b) (j-1) (arm w) := by
    intro i
    rw [applyBit,if_neg (by omega),h i]
  have m := boot e
  rwa [show applyBit x j b j=b by simp [applyBit]] at m

end Rule30.Rotor.Front.Pair.Compass.Port
