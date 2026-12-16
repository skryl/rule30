import Rule30.PentaTollEyeLatchReceipts

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false

/-- The two bits select one of four 8-site packets. The rest of the
finite initial word is shared. -/
def board (q b : Bool) : Row := fun i =>
  if i< -139074 then false else (wire (word q b)).testBit (i+139074).toNat

theorem packed (q b : Bool) : Region (board q b) (wire (word q b)) := by
  intro j _
  rw [board,if_neg (by omega),show ((-139074:Int)+↑j+139074).toNat=j by omega]

theorem size (q b : Bool) : word q b < 2^8 ∧ wire (word q b)<2^139112 := by
  cases q <;> cases b <;> decide +kernel

theorem rest (q b : Bool) (i : Int) (h : i< -139074 ∨ 38≤i) :
    board q b i=false := by
  rw [board];split
  · rfl
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (size q b).2
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem common (q b u r : Bool) : isolated (board q b) (board u r) := by
  intro i a
  rw [board,board]
  split
  · rfl
  rw [wire,wire,Nat.testBit_or,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  rcases a with h|h
  · simp [show ¬139074≤(i+139074).toNat by omega]
  have p (s d : Bool) :
      (word s d).testBit ((i+139074).toNat-139074)=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (size s d).1
      (Nat.pow_le_pow_right (by decide) (by omega)))
  simp only [Nat.testBit_or,p]

end Rule30.Penta.Toll.EyeLatch
