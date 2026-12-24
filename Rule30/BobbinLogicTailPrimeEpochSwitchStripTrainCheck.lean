import Rule30.BobbinLogicTailPrimeEpochSwitchStripWindow
import Rule30.BobbinLogicTailPrimeEpochSwitchStripHeadRun

/-! Fast kernel reduction for the finite windows in this construction.
The bits of a natural number represent consecutive cells. The kernel
checks every case after an exact proof of the transformation. -/
namespace Rule30.WriteChain.Strip.Head.Train

def bits : Word → Nat
  | [] => 0
  | a::v => (bits v <<< 1) ||| a.toNat

def fast (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 =>
    let y := fast x t
    ((y <<< 1) ||| 1) ^^^ (y ||| (y >>> 1))

def same (v : Word) (t i : Nat) (b : Word) :=
  ((fast (bits v) t >>> i) % (2^b.length)) == bits b

private theorem bitValue (v : Word) (i : Nat) : (bits v).testBit i=atBit v i := by
  induction v generalizing i with
  | nil => simp [bits,atBit]
  | cons a v ih =>
    cases i with
    | zero => cases a <;> simp [bits,Nat.testBit_or,Nat.testBit_shiftLeft,atBit]
    | succ i =>
      rw [bits,Nat.testBit_or,Nat.testBit_shiftLeft,atBit,decide_eq_true (by omega),
        Nat.add_sub_cancel,ih]
      cases a <;> simp [Nat.testBit_one_eq_true_iff_self_eq_zero]

private theorem fastBits (v : Word) (t : Nat) :
    fast (bits v) t=bits (forward v t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [forward,fast,ih]
    apply Nat.eq_of_testBit_eq
    intro i
    change ((bits (true::forward v t)) ^^^
      (bits (forward v t) ||| (bits (forward v t) >>> 1))).testBit i=_
    rw [Nat.testBit_xor,Nat.testBit_or _ (_ >>> 1),Nat.testBit_shiftRight,
      bitValue,bitValue,bitValue,bitValue,atRaw,Nat.add_comm 1 i]
    rfl

private theorem size (v : Word) (t : Nat) : (forward v t).length=v.length+t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [forward,rawSize,ih,Nat.add_assoc]

private theorem equalTake {b v : Word} (l : b.length≤v.length)
    (h : ∀i,i<b.length → atBit v i=atBit b i) : v.take b.length=b := by
  induction b generalizing v with
  | nil => rfl
  | cons a b ih =>
    cases v with
    | nil => simp at l
    | cons c v =>
      have g : c=a := h 0 (by simp)
      rw [List.length_cons,List.take_succ_cons,g,
        ih (by simpa using l) (fun i hi => h (i+1) (by simpa using hi))]

theorem certified {v b : Word} {i t : Nat} (l : i+b.length≤v.length+t)
    (h : same v t i b=true) : ((forward v t).drop i).take b.length=b := by
  apply equalTake
  · rw [List.length_drop,size];omega
  intro j k
  have g := congrArg (fun x : Nat => x.testBit j) (eq_of_beq h)
  dsimp only at g
  rw [fastBits,Nat.testBit_mod_two_pow,decide_eq_true k,Bool.true_and,
    Nat.testBit_shiftRight,bitValue,bitValue] at g
  rw [bit_drop,g]

end Rule30.WriteChain.Strip.Head.Train
