import Rule30.CompassBellCrestTempoFieldCarryLilt

/-! The certificate records the exact positions of all injected bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
open Pulse (Word)
open Recur
open Choral


open Rule30.HiddenTile.Pace (roll)
open Rule30.HiddenTile.Difference.Pivot.Tempo.Field (packet)

variable {b : Bool} {n i k t v : Nat}

theorem append (b : Bool) (v : Nat) (s : Bool) (t n m : Nat) :
    scan b v s t (n+m)=scan b (scan b v s t n).1 (scan b v s t n).2 (t+n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [←Nat.add_assoc,scan,ih,scan,Nat.add_assoc]

theorem batch (b : Bool) (n : Nat) : groups b n=scan b (pad b) true 0 (20*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [groups,ih,Nat.mul_succ,append,Nat.zero_add]

theorem result (b : Bool) (n : Nat) :
    (scan b (pad b) true 0 n).1=roll (pad b) n ∧
    ((scan b (pad b) true 0 n).2=true → ∀i<n,inspect b i (roll (pad b) i)=true) := by
  induction n with
  | zero => exact ⟨rfl,by omega⟩
  | succ n ih =>
    simp only [scan,roll,Nat.zero_add,ih.1,Bool.and_eq_true,true_and]
    intro g i l
    by_cases p : i<n
    · exact ih.2 g.1 i p
    rw [show i=n by omega];exact g.2

theorem valid (b : Bool) (i : Nat) (l : i<1200) : inspect b i (roll (pad b) i)=true := by
  have r := checked b
  rw [batch] at r
  exact (result b 1200).2 r _ l

theorem pair (b : Bool) (i : Nat) (l : i<1100) :
    cut (roll (pad b) i) (2308-2*i) 2=((primer b).testBit i).toNat ∧
    (roll (pad b) i).testBit (1104-i)=(history b).testBit i := by
  have v := valid b i (by omega)
  simpa only [inspect,if_pos l,Bool.and_eq_true,decide_eq_true_eq] using v

theorem slot (b : Bool) : cut (roll (pad b) 1100) 99 11=mask 9 b := by
  have v := valid b 1100 (by decide)
  rw [inspect,if_neg (by decide),if_pos rfl,Bool.and_eq_true,decide_eq_true_eq] at v
  exact v.1

theorem pins (b : Bool) (i : Nat) (l : i<11) :
    cut (roll (pad b) (1100+8*i)) (90-9*i) 9=packet := by
  have v := valid b (1100+8*i) (by omega)
  rw [inspect,if_neg (by omega),Bool.and_eq_true,if_pos (by omega :
    (1100+8*i-1100)%8=0 ∧ 1100+8*i≤1180),decide_eq_true_eq,
    show (1100+8*i-1100)/8=i by omega] at v
  exact v.2

theorem cutBit (v k : Nat) (l : i<n) : (cut v k n).testBit i=v.testBit (k+i) := by
  rw [cut,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [l]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
