import Rule30.BobbinLogicTailResonanceQuotientTwice

/-! Track the ancestry of the high positions that make up the next
controller. The second copy of 30 is entirely made by data descendants. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Twice
open Drift (Sends)
set_option Elab.async false

def head : Tape := [3,0]
def small : Tape := [1,3,0]
def large : Tape := [1,3,0,2,4,1,3,0]
def long : Tape := [4,2,4,1,3,3]
def short : Tape := [4,1,1,2,3,3]
def back : Tape := [1,1,2,3,3,3]

theorem initial : state 8=⟨4,head++large⟩ := by rw [normal];rfl
theorem middle : state 3=⟨4,head++small⟩ := by rw [normal];rfl
theorem endPoint : state 0=⟨3,head⟩ := by rw [normal];rfl

theorem early :
    Sends long head [0,2,4,1,3,3] [3] ∧
    Sends [0,2,4,1,3,3] large [2,4,1,3,3,4] (0::small) := by
  constructor <;> apply Reel.sound <;> decide +kernel

theorem late :
    Sends short head [0,1,1,3,3,3] [] ∧
    Sends [0,1,1,3,3,3] small back head := by
  constructor <;> apply Reel.sound <;> decide +kernel

theorem firstPass : Sends long (head++large) [2,4,1,3,3,4] (head++small) :=
  early.1.join early.2

theorem nextPass : Sends short (head++small) back head :=
  late.1.join late.2

theorem both : Sends (long++short) (head++large) ([2,4,1,3,3,4]++back) head :=
  firstPass.thenRun nextPass

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Twice
