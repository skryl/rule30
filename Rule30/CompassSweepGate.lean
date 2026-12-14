import Rule30.CompassSweepTime

/-!
One moving cell supplies the decision. At the scan address j, the
ray j+2 at either 7 or 13 blocks displays the XOR of the two records.
Two blocks later the same ray displays the second operand. The single
calibration bit per address comes from the board, independently of
the rank and the time the command was entered.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
open Gray (state index)
open Ruler (frame)

variable (q : Panel)

def lane (j m : Nat) := q.stream (2^(j+1)*m) (q.tap (j+2))
def shift (j : Nat) := 3*(q.lane j 1).toNat
def sample (j r : Nat) := q.P*(7*2^j+2^(j+1)*(q.shift j+r))
def test (x : Row) (j : Nat) := frame x (q.sample j 0) (q.tap (j+2))
def peer (x : Row) (j : Nat) := frame x (q.sample j 1) (q.tap (j+2))

theorem pattern (j m : Nat) :
    q.lane j m=decide ((m+(q.lane j 1).toNat)/2%2=1) := by
  let u := m/2
  by_cases h : m%2=0
  · have v : 2^(j+1)*m=2^(j+2)*u := by
      rw [Nat.pow_succ _ (j+1),Nat.mul_assoc,show 2*u=m by unfold u;omega]
    conv => lhs; rw [lane,v,q.active]
    unfold u
    cases q.lane j 1 <;> simp <;> omega
  have v : 2^(j+1)*m=2^(j+1)*1+2^(j+2)*u := by
    rw [Nat.pow_succ _ (j+1),Nat.mul_assoc,←Nat.mul_add,show 1+2*u=m by unfold u;omega]
  conv => lhs; rw [lane,v,q.stride]
  change (q.lane j 1 ^^ decide (u%2=1))=_
  unfold u
  cases q.lane j 1 <;> rw [Bool.eq_iff_iff] <;> simp <;> omega

theorem slot {n j : Nat} (h : j=index n) (r : Nat) :
    frame (q.row n) (q.sample j r) (q.tap (j+2))=
      decide ((n/2^(j+1)+r)/2%2=1) := by
  obtain ⟨k,e⟩ := Chime.residue h
  let d := n/2^(j+1)
  have t : n+1=2^j+2^(j+1)*d := by
    rw [Turn.starts h,Nat.mul_succ,←Nat.mul_assoc,←Nat.pow_succ,Nat.add_comm]
  have f : Chime.phase n+(7*2^j+2^(j+1)*(q.shift j+r))=
      2^(j+1)*(d+8*k+4+(q.shift j+r)) := by
    rw [e,t,show 2^(j+4)=2^(j+1)*8 from Nat.pow_add 2 (j+1) 3,Nat.mul_assoc _ 8]
    simp only [Nat.mul_add (2^(j+1))]
    rw [show 2^(j+1)*4=8*2^j by rw [Nat.pow_succ];omega]
    omega
  rw [sample,Chime.Panel.row,q.offset,f]
  change q.lane j _=_
  rw [q.pattern,shift]
  unfold d
  exact decide_eq_decide.mpr (by omega)

theorem decision {n j : Nat} (h : j=index n) :
    q.test (q.row n) j=mismatch n j ∧
      q.test (q.row n) j=decide (j<target n) := by
  have e : q.test (q.row n) j=mismatch n j := by
    rw [test,q.slot h,Nat.add_zero,(choose h).1,
      show j+2=1+(j+1) by omega,Nat.testBit_add,Nat.testBit_add_one,Nat.testBit_zero]
  exact ⟨e,e.trans (choose h).2⟩

theorem operand {n j : Nat} (h : j=index n) :
    q.peer (q.row n) j=(state n).record (j+1) := by
  rw [peer,q.slot h,(Turn.terms h).2]
  by_cases v : n/2^(j+1)%2=1 <;> rw [Bool.eq_iff_iff] <;> simp [v] <;> omega

end Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
