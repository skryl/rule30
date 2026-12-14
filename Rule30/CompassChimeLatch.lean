import Rule30.CompassChimeGate

/-!
At one and twenty-nine blocks of the address clock a single
cell displays the tentative new first bit. It enables the joint
test. Both readings lie in the short command. The second reading
comes after the gate has made its final measurement.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime.Panel
open Gray (index state)
open Ruler (frame)
open Tally (Board)

variable (q : Panel)

def pulse (j : Nat) := q.P*2^j
def latch (x : Row) (j : Nat) := frame x (q.pulse j) (q.tap (j+1))
def long (x : Row) (j : Nat) := q.latch x j && q.reject x j false

theorem fromSeed (t : Nat) :
    q.stream t=frame q.e.seed (q.P*t+1) := by
  rw [Turn.Panel.stream,HeadContact.Train.phase,←Ruler.add,Board.P,HeadContact.Train.spacing,
    Nat.mul_assoc,show q.age q.cap=1 by rw [Board.age,Board.L];omega]

theorem starts (j : Nat) : q.stream 0 (q.tap j)=false := by
  have h := (q.geometry j).2.1
  have p := (q.geometry j).1
  unfold Board.source at h
  rw [q.fromSeed,Nat.mul_zero,Nat.zero_add,frame]
  exact (q.e.start.after 1).2 _ (by omega)

theorem active (j k : Nat) : q.stream (2^j*k) (q.tap j)=decide (k%2=1) := by
  rw [←Nat.zero_add (2^j*k),q.stride,q.starts,Bool.false_xor]

theorem offset (t k : Nat) : frame (q.stream t) (q.P*k)=q.stream (t+k) := by
  have e := q.continuous (show t≤t+k by omega)
  rwa [Nat.add_sub_cancel_left] at e

theorem tentative {n j : Nat} (h : j=index n) :
    q.latch (q.row n) j=(!(state n).record j) := by
  obtain ⟨k,u⟩ := residue h
  let m := n/2^(j+1)
  have e : phase n+2^j=2^(j+1)*(m+1+8*k) := by
    rw [u,Turn.starts h,show 2^(j+4)=2^(j+1)*8 from Nat.pow_add 2 (j+1) 3,
      Nat.mul_assoc (2^(j+1)),Nat.mul_add (2^(j+1)) (m+1),
      Nat.pow_succ,Nat.mul_assoc (2^j) 2 (m+1),Nat.mul_succ 2,
      show 2*m+2=2*m+1+1 by omega,Nat.mul_succ (2^j) (2*m+1)]
    unfold m
    simp only [Nat.pow_succ 2 j]
    omega
  rw [latch,row,pulse,q.offset,e,q.active,(Turn.terms h).1]
  change decide ((m+1+8*k)%2=1)=(!decide (m%2=1))
  by_cases p : m%2=1
  · simp [p,show (m+1+8*k)%2≠1 by omega]
  simp [p,show (m+1+8*k)%2=1 by omega]

theorem late (n j : Nat) :
    frame (q.row n) (29*q.pulse j) (q.tap (j+1))=q.latch (q.row n) j := by
  have e : 29*q.pulse j=q.P*(2^j+2^(j+1)*14) := by
    rw [pulse,Nat.pow_succ,Nat.mul_add,Nat.mul_comm 29,Nat.mul_comm _ 14,Nat.mul_assoc]
    simp only [←Nat.mul_assoc,Nat.mul_comm 14]
    omega
  rw [e,latch,row,pulse,q.offset,q.offset,←Nat.add_assoc,q.stride];simp

theorem onTime (j : Nat) :
    q.pulse j<q.start j false ∧ q.finish j false≤29*q.pulse j ∧
      29*q.pulse j<q.P*fast j ∧ q.P*fast j<q.start j true := by
  have p := q.e.positive q.i
  have u := Nat.two_pow_pos j
  have a := (Turn.ordered (q.lane j)).2
  change (q.offsets j).2≤11 at a
  have f := Nat.mul_le_mul_left (2^(j+1)) (show 3+(q.offsets j).2≤14 by omega)
  have g := Nat.mul_le_mul_left (2^(j+1))
      (show 52≤3+(49+16*j)+(q.offsets j).1 by omega)
  have r := (q.window j false).1
  have m : 29*q.pulse j=q.P*(29*2^j) := by rw [pulse,Nat.mul_left_comm]
  rw [m]
  refine ⟨Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (by omega : 2^j<6*2^j) p) r,
    Nat.mul_le_mul_left _ ?_,Nat.mul_lt_mul_of_pos_left ?_ p,Nat.mul_lt_mul_of_pos_left ?_ p⟩
  · rw [date,shift,if_neg (by decide),Nat.add_zero,Turn.unit]
    rw [Nat.pow_succ] at f ⊢
    omega
  · unfold fast;omega
  rw [date,shift,if_pos rfl,Turn.unit,fast]
  rw [Nat.pow_succ] at g ⊢
  omega

theorem enabled {n j : Nat} (h : j=index n) : q.long (q.row n) j=Turn.branch n j := by
  rw [long,q.tentative h,(q.decision h).1,Turn.inputs h]
  simp

end Rule30.Rotor.Front.Pair.Compass.Chime.Panel
