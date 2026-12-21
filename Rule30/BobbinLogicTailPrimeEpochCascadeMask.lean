import Rule30.BobbinLogicTailPrimeEpochStreamPack

/-!
Bit planes for all pairs of two-input and three-input Boolean tables.
A lane has two low addresses, 27 program cells and two free operands.
All mask calculations are certificate machinery outside the automaton.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Cascade
open Program.Stream

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

variable {i j n : Nat}

def stripe (j : Nat) :=
  tiles (31*2^(j+1)) (2^(11-j)) (tiles 31 (2^j) 1 <<< (31*2^j))

def ones := tiles 31 4096 1
def literal (b : Bool) := if b then ones else 0
def strip (z j : Nat) := (z >>> j) &&& ones

theorem one (h : i<4096) : ones.testBit (31*i)=true := by
  exact tiled (m:=31) (j:=0) (by decide : 1<2^31) h (by decide)

theorem lit (h : i<4096) (b : Bool) : (literal b).testBit (31*i)=b := by
  cases b <;> simp [literal,one h]

theorem stripped (h : i<4096) (z j : Nat) :
    (strip z j).testBit (31*i)=take 31 i z j := by
  rw [strip,Nat.testBit_and,Nat.testBit_shiftRight,one h,Bool.and_true,take,Nat.add_comm]

private theorem small (n : Nat) : tiles 31 n 1 < 2^(31*n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have u := Nat.mul_le_mul_left (2^31) (Nat.succ_le_of_lt ih)
    rw [tiles_succ (by decide),Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^(31*n))]
    rw [Nat.mul_succ] at u
    omega

private theorem mark (l : n<2^(j+1)) : n.testBit j=decide (n≥2^j) := by
  rw [Nat.pow_succ] at l
  by_cases h : n≥2^j
  · have e : n=2^j*1+(n-2^j) := by omega
    conv => lhs;rw [e,Nat.testBit_two_pow_mul_add _ (by omega : n-2^j<2^j)]
    simp [h]
  have e : n=2^j*0+n := by simp
  conv => lhs;rw [e,Nat.testBit_two_pow_mul_add _ (by omega : n<2^j)]
  simp [h]

theorem index (h : i<4096) (l : j<12) :
    (stripe j).testBit (31*i)=i.testBit j := by
  let p := 2^(j+1)
  have p0 : 0<p := Nat.pow_pos (by decide)
  have b : p=2^j*2 := Nat.pow_succ _ _
  have q : i/p<2^(11-j) := by
    apply (Nat.div_lt_iff_lt_mul p0).mpr
    rw [show 2^(11-j)*p=4096 from by
      unfold p;rw [←Nat.pow_add,show 11-j+(j+1)=12 by omega]]
    exact h
  have s : tiles 31 (2^j) 1 <<< (31*2^j)<2^(31*p) := by
    rw [Nat.shiftLeft_eq,show 31*p=31*2^j+31*2^j by omega,Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (small _) (Nat.pow_pos (by decide))
  have c := Nat.mod_lt i p0
  have u : (i%p).testBit j=i.testBit j := by
    unfold p
    rw [Nat.testBit_mod_two_pow,decide_eq_true (Nat.lt_succ_self _),Bool.true_and]
  have a : 31*i=31*p*(i/p)+31*(i%p) := by
    rw [Nat.mul_assoc,←Nat.mul_add,Nat.div_add_mod]
  rw [stripe,←u,mark c,a,tiled s q (by omega),Nat.testBit_shiftLeft]
  by_cases h : i%p≥2^j
  · rw [decide_eq_true (by omega : 31*(i%p)≥31*2^j),Bool.true_and,
      show 31*(i%p)-31*2^j=31*(i%p-2^j)+0 by omega,
      tiled (by decide) (by omega : i%p-2^j<2^j) (by decide),decide_eq_true h]
    rfl
  rw [decide_eq_false (by omega : ¬31*(i%p)≥31*2^j),Bool.false_and,decide_eq_false h]

end Field.Pair.Prime.Epoch.Half.Memory.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
