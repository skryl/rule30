import Rule30.TrackBeaconLaunchField

/-!
A finite prefix and a 28-period tail exactly specify the inverse
12 ticks before the generated record. Only forward Rule 30 is used in
the orbit. A packed certificate checks all the nonperiodic sites.
-/
namespace Rule30.TrackBeaconLaunch
open TrackBeaconGrowth (Trial select active)
open RingScan
open Plan.Packed (pack pack_bit)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def material (c : Trial) : Tape := fun i => board c (20-↑i)

def prefixBits (c : Trial) : Nat :=
  match c.val with
  | 0 => 0x202c80b202a7e780
  | 1 => 0x202c80b203111e80
  | 2 => 0x202c80b202cca070
  | 3 => 0x4c993264c992cb70
  | _ => 0x8079fb1ea17e0b70

def repeated (c : Trial) : Nat :=
  match c.val with
  | 0 | 1 | 2 => 0x202c80b
  | 3 => 0x4c99326
  | _ => 0x8079fa0

def bank (c : Trial) : Tape := fun i =>
  if i<64 then (prefixBits c).testBit i else (repeated c).testBit ((i-64)%28)

def advance (n : Nat) := n ^^^ ((n <<< 1) ||| (n <<< 2))
def packed (x : Tape) (bound : Nat) : Nat → Nat
  | 0 => pack x bound
  | t+1 => advance (packed x bound t)

theorem fast (x : Tape) (bound t i : Nat) (l : i<bound) :
    (packed x bound t).testBit i=steps x t i := by
  induction t generalizing i with
  | zero => rw [packed,pack_bit,decide_eq_true l,Bool.true_and];rfl
  | succ t ih =>
    rw [packed,advance,Nat.testBit_xor,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,steps]
    match i with
    | 0 => simp [push,ih _ l]
    | 1 => simp [push,ih _ l,ih 0 (by omega)]
    | i+2 =>
      rw [push,decide_eq_true (by omega),decide_eq_true (by omega),
        Bool.true_and,Bool.true_and,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
      rfl

theorem repeats (c : Trial) (n : Nat) : Repeats (steps (bank c) n) (64+2*n) 28 := by
  induction n with
  | zero =>
    intro i l
    rw [steps,bank,bank,if_neg (by omega),if_neg (by omega),
      show (i+28-64)%28=(i-64)%28 by omega]
  | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,steps];exact ih.push

private theorem tail (c : Trial) : Repeats (material c) 88 28 := by
  intro i h
  simp only [material,board,if_neg (show ¬(c.val=4 ∧ 20-↑(i+28:Nat)=(6:Int)) by omega),
    if_neg (show ¬(c.val=4 ∧ 20-↑i=(6:Int)) by omega),sample_eq]
  rw [show 20-↑(i+28:Nat)=(20-↑i-28:Int) by omega]
  exact periodic _ _ 7 _ (by omega) 28 (by decide) (by decide)

private theorem prefixCheck : ∀ c : Trial,
    (packed (bank c) 116 12 &&& Plan.Packed.ones 116)=pack (material c) 116 := by
  decide +kernel

theorem cycle (c : Trial) : steps (bank c) 12=material c := by
  have check (i : Nat) (hi : i<116) : steps (bank c) 12 i=material c i := by
    have h := congrArg (fun r : Nat => r.testBit i) (prefixCheck c)
    dsimp only at h
    rwa [Nat.testBit_and,Plan.Packed.ones_bit,pack_bit,decide_eq_true hi,
      Bool.and_true,Bool.true_and,fast _ _ _ _ hi] at h
  funext i
  by_cases h : i<88
  · exact check _ (by omega)
  let j := 88+(i-88)%28
  have m : j<116 ∧ 88≤j := by unfold j;omega
  have e : j+28*((i-88)/28)=i := by unfold j;omega
  rw [← e, (repeats c 12).multiple _ _ m.2,(tail c).multiple _ _ m.2]
  exact check _ m.1

theorem observed (c : Trial) (t : Nat) (j : Int) :
    run (row (material c)) t j=run (board c) t (20+j) := by
  induction t generalizing j with
  | zero =>
    rw [run,run,row]
    split
    · exact (ahead c _ (by omega)).symm
    rw [material,show 20-↑(-j).toNat=(20+j:Int) by omega]
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih]
    congr 2 <;> omega

def lag (y : Bool) := if y then 12 else 11
def sample (c : Trial) (y : Bool) (d i : Nat) :=
  run (board c) (date d (lag y)) (20+↑(date d (lag y))-↑i)

theorem physical (c : Trial) (y : Bool) (d i : Nat) (a : 12≤d) (e : i<d) :
    sample c y d i=(if y then bank c else push (bank c)) i := by
  have f := observe (material c) d (lag y) i (by cases y <;> unfold lag <;> simp <;> omega) e
  rw [atTime,Cascade.frame,observed,Int.zero_add,← Int.add_sub_assoc,←cycle] at f
  unfold sample
  rw [f]
  cases y
  · rw [show steps (bank c) 12=steps (push (bank c)) 11 from steps_add (bank c) 1 11,
      show lag false=11 from rfl,reverse_cancel]
    rfl
  rw [show lag true=12 from rfl,reverse_cancel]
  rfl

end Rule30.TrackBeaconLaunch
