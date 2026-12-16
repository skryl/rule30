import Rule30.TrackQuorumScan

/-! Bit sets of raw observations in the common Queue header.
Bit k of a column records physical date k. Only dates at least
64 are sampled, after the entire central band has entered the cone. -/
namespace Rule30.TrackQuorum.Pursuit.Record
open Plan.Packed (ones ones_bit)
open Header (reference)
open Scan
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def record (i : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1,t,x => ((record i n (t+1) (act x)) <<< 1) ||| ((x >>> (t+i+2-16)) &&& 1)

def column (i : Nat) := record i 2200 0 (act start)
def signed (i : Nat) (b : Bool) := if b then column i else column i ^^^ ones 2200

def ticks (m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (ticks m n <<< m) ||| 1

def mask (m : Nat) := ticks m (2112/m) <<< 64

theorem sample {n t x : Nat} (a : RowAt (t+1) x) (i k : Nat)
    (l : k<n) (h : 64≤t+k) :
    (record i n t x).testBit k=run reference (t+k+1) (i-16+1) := by
  induction n generalizing t x k with
  | zero => omega
  | succ n ih =>
    rw [record,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight]
    cases k with
    | zero =>
      rw [decide_eq_false (by decide),Bool.false_and,Bool.false_or,
        Nat.testBit_one_eq_true_iff_self_eq_zero.mpr rfl,Bool.and_true,Nat.add_zero,Nat.add_zero,
        a,cell,if_pos (by omega),show ((i:Int)-16+1+↑(t+1)).toNat=t+i+2-16 by omega]
    | succ k =>
      have v : (1:Nat).testBit (k+1)=false :=
        Bool.eq_false_iff.mpr (fun z => by
          have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp z;omega)
      rw [v,Bool.and_false,Bool.or_false,decide_eq_true (by omega),Bool.true_and,
        Nat.add_sub_cancel,ih a.next _ (by omega) (by omega),show t+1+k=t+(k+1) by omega]

theorem signedBit (i k : Nat) (b : Bool) (l : k<2200) (h : 64≤k) :
    (signed i b).testBit k=true ↔ run reference (k+1) (i-16+1)=b := by
  have r := sample (n:=2200) origin.next i k l (by omega)
  rw [Nat.zero_add] at r
  cases b <;> simp only [signed,column,Bool.false_eq_true,if_true,if_false,r,
    Nat.testBit_xor,ones_bit,decide_eq_true l,Bool.xor_true,Bool.not_eq_true']

theorem tick {m n k : Nat} (h : (ticks m n).testBit k=true) : ∃d,d<n ∧ k=m*d := by
  induction n generalizing k with
  | zero => simp [ticks] at h
  | succ n ih =>
    rw [ticks,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    rcases h with ⟨l,v⟩|rfl
    · obtain ⟨d,g,e⟩ := ih v
      exact ⟨d+1,by omega,by rw [Nat.mul_succ];omega⟩
    exact ⟨0,by omega,by simp⟩

theorem slot {m k : Nat} (h : (mask m).testBit k=true) :
    64≤k ∧ k<2198 ∧ ∃d,k=64+m*d := by
  rw [mask,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨d,l,g⟩ := tick h.2
  have a := Nat.le_trans (Nat.mul_le_mul_left m (Nat.le_of_lt l)) (Nat.mul_div_le _ _)
  exact ⟨h.1,by omega,d,by omega⟩

theorem bit {u : Nat} (h : u≠0) : ∃k,u.testBit k=true := by
  apply Classical.byContradiction
  intro v
  exact h (Nat.eq_of_testBit_eq fun i => by simp [Bool.eq_false_iff.mpr fun e => v ⟨i,e⟩])

end Rule30.TrackQuorum.Pursuit.Record
