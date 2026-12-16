import Rule30.DoubleRelayBobbinTrackHeddlePaceData

/-! Contacts on the first open column can never occur on consecutive
returns. The proof leaves the eastern extension free on every tick. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace
open Center.Reverse (word short)
open Center.Masks (full zeroes pre pre_step full_bit zeroes_bit)
set_option Elab.async false

def low (k : Nat) := zeroes k 2 &&& zeroes k 3

def any (k : Nat) := (full k ^^^ zeroes k 0) &&& (full k ^^^ zeroes k 1)

def backward (k : Nat) : Nat → Nat → Nat
  | 0, a => a
  | t+1, a => backward k t (pre k (Hold.out true t) a)

variable {x : Row} {n k t a : Nat}

theorem projected (h : Hold.Safe x true)
    (g : (backward k t a).testBit (word x 3 k)=true) :
    a.testBit (word (run x t) 3 k)=true := by
  induction t generalizing a with
  | zero => exact g
  | succ t ih =>
    apply pre_step (run x t) 2
    rw [show run x t 2=Hold.out true t from h.trace t]
    exact ih g

theorem belongs (h : Hold.Safe x true) (u : 4≤k) :
    (any k).testBit (word x 3 k)=true := by
  have f {i : Nat} (l : i<k) :
      (full k ^^^ zeroes k i).testBit (word x 3 k)=x (3+↑i) := by
    rw [Nat.testBit_xor,full_bit,decide_eq_true (short ..),zeroes_bit l (short ..),
      Center.word_bit _ _ l]
    cases x (3+↑i) <;> rfl
  rw [any,Nat.testBit_and,f (by omega),f (by omega),Bool.and_eq_true]
  exact h.result.2

theorem low_iff (x : Row) (u : 4≤k) : (low k).testBit (word x 3 k)=true ↔ quiet x := by
  rw [low,Nat.testBit_and,Bool.and_eq_true,zeroes_bit (by omega) (short ..),
    zeroes_bit (by omega) (short ..),Center.word_bit _ _ (by omega),
    Center.word_bit _ _ (by omega)]
  simp [quiet]

private theorem checked :
    (any 7 &&& low 7) &&& backward 7 11 (full 7 ^^^ low 7) = (any 7 &&& low 7) := by
  decide +kernel

theorem noNext (h : Hold.Safe x true) {n : Nat} (g : contact x n) :
    ¬contact x (n+1) := by
  let y := run x (11*n)
  have r : Hold.Safe y true := h.cycle n
  have q := congrArg (fun a => Nat.testBit a (word y 3 7)) checked
  dsimp only at q
  rw [Nat.testBit_and,Nat.testBit_and,belongs r (by decide),
    (low_iff y (by decide)).mpr g,Bool.true_and,Bool.true_and] at q
  have p := projected r q
  intro e
  rw [contact,show 11*(n+1)=11*n+11 by omega,run_add] at e
  rw [Nat.testBit_xor,full_bit,decide_eq_true (short ..),
    (low_iff _ (by decide)).mpr e] at p
  contradiction

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace
