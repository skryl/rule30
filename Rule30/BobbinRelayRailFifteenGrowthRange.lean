import Rule30.BobbinRelayRailFifteenGrowth

/-! Bit-parallel propagation of the two guarantees. The two extra
rays before the block may be arbitrary, so the result covers every
continuation of a partially specified vertical trace. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Range
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 1800000

def readCell (s : Strip) (i : Nat) := (s.1.testBit i,s.2.testBit i)
def advance (s : Strip) : Strip :=
  let one := (s.1 <<< 1) ||| (s.1 <<< 2)
  let off := (s.2 <<< 1) &&& (s.2 <<< 2)
  ((s.1 &&& off) ||| (s.2 &&& one),(s.2 &&& off) ||| (s.1 &&& one))

theorem ordinary (s : Strip) (i : Nat) : readCell (advance s) (i+2)=
    evolve (readCell s i) (readCell s (i+1)) (readCell s (i+2)) := by
  simp only [advance,readCell,evolve,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft]
  simp [Bool.and_comm,Bool.or_comm]

theorem opening (s : Strip) : readCell (advance s) 0=evolve (false,false)
    (false,false) (readCell s 0) := by simp [advance,readCell,evolve]

theorem second (s : Strip) : readCell (advance s) 1=evolve (false,false)
    (readCell s 0) (readCell s 1) := by simp [advance,readCell,evolve]

def Inside (x : Tape) (n l : Nat) (s : Strip) :=
  ∀ i<l+2,fits (readCell s i) (x (n+2+i))=true

variable {x : Tape} {n l : Nat} {s : Strip}

theorem Inside.step (h : Inside x n l s) : Inside (push x) n l (advance s) := by
  intro i hi
  match i with
  | 0 =>
    rw [opening,Nat.add_zero,push]
    exact safe _ _ _ _ _ _ rfl rfl (h 0 (by omega))
  | 1 =>
    rw [second,show n+2+1=n+1+2 by omega,push]
    exact safe _ _ _ _ _ _ rfl (h 0 (by omega)) (h 1 (by omega))
  | k+2 =>
    rw [ordinary,←Nat.add_assoc,push]
    exact safe _ _ _ _ _ _ (h k (by omega)) (h (k+1) (by omega)) (h (k+2) (by omega))

def exactEnd (l : Nat) (s : Strip) : Carry → Bool
  | hot => s.1.testBit (l+1)
  | warm => s.2.testBit (l+1) && s.1.testBit l
  | cold => s.2.testBit (l+1) && s.2.testBit l

theorem Inside.finished (h : Inside x n l s) {q : Carry} (t : exactEnd l s q=true) :
    state (push x) (n+2+(l+2))=q := by
  rw [←Nat.add_assoc,decode]
  have a := h l (by omega)
  have b := h (l+1) (by omega)
  rw [←Nat.add_assoc] at b
  cases q <;> simp only [fits,readCell,exactEnd,triple] at * <;> grind

def pack (w l : Nat) : Strip := (w,w ^^^ (2^(l+2)-1))

theorem inside {w : Nat} (h : Window x (n+2) (l+2) w.testBit) : Inside x n l (pack w l) := by
  intro i hi
  rw [h i hi]
  simp [fits,readCell,pack,Nat.testBit_two_pow_sub_one,hi]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Range
