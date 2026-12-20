import Rule30.LampStopQuintWakeActFullData

/-!
Three independent literal operands. A fixed plate turns the third
operand into an even-parity flag for the entire triple. Its other
outputs are the first two operands. The resulting eight-state wake
runs indefinitely on the same orbit.
-/
namespace Rule30.LampStop.Quint.Wake.Act.Triple
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

def data (b c d : Bool) := Full.data 10 b c ||| (d.toNat <<< 19)
def flag (b c d : Bool) := !(b ^^ c ^^ d)
def out (b c d : Bool) : Index := ⟨c.toNat+2*(flag b c d).toNat,by
  cases b <;> cases c <;> cases d <;> decide⟩

theorem results (b c d : Bool) :
    lo (out b c d)=c ∧ hi (out b c d)=flag b c d := by
  revert b c d
  decide +kernel

theorem pins (b c d : Bool) :
    (data b c d).testBit 9=b ∧ (data b c d).testBit 20=c ∧ (data b c d).testBit 19=d := by
  revert b c d
  decide +kernel

theorem rest (b c d : Bool) (n : Nat) (a : n≠9) (l : n≠20) (r : n≠19) :
    (data b c d).testBit n=(data false false false).testBit n := by
  rw [data,data,Nat.testBit_or,Nat.testBit_or,Full.rest _ _ _ _ a l]
  cases d
  · rfl
  change (_ || ((1:Nat) <<< 19).testBit n)=_
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_false (Ne.symm r)]
  simp

def load (m : Nat) (b c d : Bool) : Row := fun r =>
  if 60*↑m≤r ∧ r<60*↑m+1100 then
    (data b c d).testBit (r-60*↑m).toNat
  else stock 0 r

theorem installed (m : Nat) (b c d : Bool) :
    Patch (load m b c d) (60*m) 1100 (data b c d) := by
  constructor
  · intro k i l
    rw [load,if_neg (by omega),←stock_shift m]
    unfold stock
    congr 1;omega
  intro k l
  rw [load,if_pos (by omega),show (60*↑m+↑k-60*↑m:Int).toNat=k by omega]

def valid (b c d : Bool) :=
  travel (size b (out b c d)) (word b (out b c d)) 76 1100 (data b c d)

private theorem ok000 : valid false false false=true := by decide +kernel
private theorem ok001 : valid false false true=true := by decide +kernel
private theorem ok010 : valid false true false=true := by decide +kernel
private theorem ok011 : valid false true true=true := by decide +kernel
private theorem ok100 : valid true false false=true := by decide +kernel
private theorem ok101 : valid true false true=true := by decide +kernel
private theorem ok110 : valid true true false=true := by decide +kernel
private theorem ok111 : valid true true true=true := by decide +kernel

theorem table (b c d : Bool) : valid b c d=true := by
  cases b <;> cases c <;> cases d
  · exact ok000
  · exact ok001
  · exact ok010
  · exact ok011
  · exact ok100
  · exact ok101
  · exact ok110
  exact ok111

theorem fire {x : Row} {j : Int} {b c d : Bool} (h : Patch x j 1100 (data b c d)) :
    Live (run x 6840) (j-2280) b (out b c d) := by
  have u := h.travel (table b c d)
  rw [show 90*76=6840 by rfl,show (30:Int)*↑(76:Nat)=2280 by rfl] at u
  exact u

end Rule30.LampStop.Quint.Wake.Act.Triple
