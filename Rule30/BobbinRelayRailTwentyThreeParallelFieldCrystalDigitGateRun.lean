import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDigitGate

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Two complete 48-tick pulses keep the raw instruction unchanged. A single pulse selects the upper half of a four-entry table.
-/

namespace Field.Crystal.Digit
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Gate
variable {f : Fn} {b p : Bool}

def odd (i : Nat) := decide (i%2=1)

theorem order (f : Fn) : Steady pair (pulse f) (word f) 20 ∧ (pulse f).length=96 := by
  have e := stable f
  simp only [stays,Bool.and_eq_true,decide_eq_true_eq] at e
  exact ⟨steady rfl e.2,e.1.symm⟩

theorem lanes (i : Nat) :
    Twin.train pulse48.reverse [] (2*i)=Twin.train pair [] i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_comm,append_train,Twin.train,ih]
    rfl

theorem split (h : live x n (2*i+p.toNat) b) : Future x n (film pair i (up p b)) := by
  rw [live,film,Nat.add_comm,append_train,List.reverse_append,List.append_assoc,lanes] at h
  rw [film]
  cases p
  · exact h
  rw [up,if_pos rfl]
  have e : (Twin.train pulse48.reverse [] true.toNat).reverse=pulse48 := by rfl
  rwa [e] at h

theorem carry (hn : 2≤n) (h : live x n (2*i+p.toNat) b)
    (d : Window x n 20 (word f).testBit) :
    Future x (n+20) (film (pulse f) i (result f p b)) := by
  have e := valid f p b
  rw [test,Bool.and_eq_true] at e
  have l : 4≤(up p b).length := by cases p <;> cases b <;> decide
  have m : Piece (up p b) (result f p b) 20 (word f) := piece (l:=18) l e.1
  exact m.lift (order f).1 (order f).2.symm i hn (split h) d

theorem emit (hn : 2≤n) (h : live x n (2*i+p.toNat) b)
    (d : Window x n 20 (word f).testBit) :
    steps x (96*i+atTime p) (n+19)=value f p b := by
  have g := (Live.split (carry hn h d)).2
  rw [train_len,(order f).2,List.length_nil,Nat.add_zero] at g
  have m : Mark (steps x (96*i)) (n+19+1) (result f p b) := ⟨g⟩
  have e := valid f p b
  simp only [test,Bool.and_eq_true,beq_iff_eq] at e
  cases w : (result f p b)[atTime p]? with
  | none => simp [w] at e
  | some q =>
    rw [steps_add,Field.extract m _ w]
    simpa [w] using e.2

theorem run (hn : 2≤n) (h : live x n i b) (d : Window x n 20 (word f).testBit) :
    steps x (48*i+108) (n+19)=value f (odd i) b := by
  have a : (odd i).toNat=i%2 := by
    by_cases k : i%2=1
    · simp [odd,k]
    simp [odd,show i%2=0 by omega]
  have z : live x n (2*(i/2)+(odd i).toNat) b := by
    rw [show 2*(i/2)+(odd i).toNat=i by omega]
    exact h
  have e := emit hn z d
  rwa [show 96*(i/2)+atTime (odd i)=48*i+108 by unfold atTime;omega] at e

end Gate

end Field.Crystal.Digit

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
