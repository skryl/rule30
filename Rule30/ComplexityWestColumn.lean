import Rule30.ComplexityWestArchive

/-!
The column certificate gives temporal words in low-bit-first order.
Here the word at column i, phase k, is related to the two preceding
words at phase k and to itself at phase k+1.
-/
namespace Rule30.Complexity.West.Wheel
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Epoch.Half.Memory.Program.Stream
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 800000

def cell (i t : Nat) := archive.testBit (16*i+t%16)

variable {i j k a b c : Nat}

theorem shiftedBit (v : Nat) (l : i<34861) (h : k<16) :
    (advance v).testBit (16*i+k)=v.testBit (16*i+(k+1)%16) := by
  rw [advance,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,
    tiled (by decide : 32767<2^16) l h,tiled (by decide : 32768<2^16) l h,
    Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  have a : (32767:Nat).testBit k=decide (k<15) :=
    Nat.testBit_two_pow_sub_one (n:=15) (i:=k)
  have b : (32768:Nat).testBit k=decide (15=k) :=
    Nat.testBit_two_pow (n:=15) (m:=k)
  rw [a,b]
  by_cases d : k<15
  · rw [decide_eq_true d,decide_eq_false (by omega : ¬15=k),
        Nat.mod_eq_of_lt (by omega : k+1<16)]
    simp [show 1+(16*i+k)=16*i+(k+1) by omega]
  rw [show k=15 by omega]
  simp [show 16*i+15≥15 by omega]

theorem evolves (l : i<34861) (m : 2≤i) (t : Nat) :
    cell i (t+1)=(cell (i-2) t ^^ (cell (i-1) t || cell i t)) := by
  have z := shiftedBit archive l (Nat.mod_lt t (by decide : 0<16))
  rw [checked,rule,Nat.testBit_mod_two_pow,decide_eq_true (by omega : 16*i+t%16<16*34861),
      Bool.true_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
      decide_eq_true (by omega : 16*i+t%16≥32),decide_eq_true (by omega : 16*i+t%16≥16),
      Bool.true_and,Bool.true_and,show 16*i+t%16-32=16*(i-2)+t%16 by omega,
      show 16*i+t%16-16=16*(i-1)+t%16 by omega,
      show (t%16+1)%16=(t+1)%16 by omega] at z
  exact z.symm

theorem gathered (z : Nat) (h : (gather z k).testBit j=true) :
    ∃r≤k, z.testBit (j+r)=true := by
  induction k with
  | zero => exact ⟨0,by decide,h⟩
  | succ k ih =>
    rw [gather,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
    rcases h with h|h
    · obtain ⟨r,l,e⟩ := ih h
      exact ⟨r,by omega,e⟩
    · exact ⟨k+1,by omega,by rw [Nat.add_comm];exact h⟩

theorem active (lo : 400≤i) (hi : i<34861) : ∃r<16, cell i r=true := by
  have a := allReset
  unfold resets at a
  have e := congrArg (fun z : Nat => z.testBit (16*(i-400)+0)) a
  dsimp only at e
  rw [Nat.testBit_and,tiled (by decide : 1<2^16) (by omega : i-400<34461)
    (by decide : 0<16),show (1:Nat).testBit 0=true by rfl,Bool.and_true] at e
  obtain ⟨r,l,v⟩ := gathered _ e
  rw [Nat.testBit_shiftRight,show 6400+(16*(i-400)+0+r)=16*i+r by omega] at v
  exact ⟨r,by omega,by rwa [cell,Nat.mod_eq_of_lt (by omega : r<16)]⟩

theorem high (lo : 400≤i) (hi : i<34861) (t : Nat) :
    ∃d<16, cell i (t+d)=true := by
  obtain ⟨r,l,v⟩ := active lo hi
  let d := (r+16-t%16)%16
  refine ⟨d,by unfold d;omega,?_⟩
  rw [cell,show (t+d)%16=r%16 by unfold d;omega]
  exact v

end Rule30.Complexity.West.Wheel
