import Rule30.TwoFiveVelocityCarryCheck
import Rule30.TwoFiveVelocityChain

/-! An extra four-pass period leaves the guarded header and
two data cells unchanged and conditionally toggles a third. -/
namespace Rule30.Two.Feedback.Five.Arrival.Carry
open Rotor.Front (evolve)
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.DoubleTape.Direction (Strip stockWord prepared paired)
open Packet (Has)
open Ruler (frame)

def payload (a b c : Bool) := a.toNat+2*b.toNat+4*c.toNat
def atGate (a b c : Bool) := 24+payload (a ^^ !c) b c
def update (a c : Bool) (m : Nat) := a ^^ (decide (m%2=1) && !c)
def source (a b c : Bool) : Row := fun j =>
  if j<201 then (raw a b c).testBit (j-179).toNat else stock 0 j
def board (a b c : Bool) := frame (source a b c) 58

variable {x : Row} {a b c : Bool} {v z : Nat} {xs : List Nat}

theorem raw.bound (a b c : Bool) : raw a b c<2^22 := by decide +revert

private theorem source.strip (a b c : Bool) : Strip (source a b c) 22 (raw a b c) := by
  refine ⟨raw.bound a b c,?_,fun _ hi => if_neg (by omega)⟩
  intro i hi
  change source a b c (179+i)=_
  rw [source,if_pos (by omega),show ((179:Int)+i-179).toNat=i by omega]

theorem board.top (a b c : Bool) (j : Int) (hi : 184≤j) :
    board a b c j=prepared false true true j := by
  apply Ruler.same _ 58 j hi
  intro i lo
  by_cases lt : i<201
  · have tab (q r s : Bool) (k : Fin 17) :
        source q r s (184+k.val)=paired false false true true true (184+k.val) := by
      decide +revert +kernel
    rw [show i=184+↑(i-184).toNat by omega]
    exact tab a b c ⟨(i-184).toNat,by omega⟩
  rw [source,if_neg lt,paired,if_neg (by omega)]

private theorem chunks (h : Strip x 22 v) (m : Nat) :
    Strip (frame x (101*m)) 22 (trail v m) := by
  induction m generalizing x v with
  | zero => rw [Nat.mul_zero,Ruler.origin,trail];exact h
  | succ m ih =>
    rw [show 101*(m+1)=101+101*m by omega,Ruler.add,trail]
    exact ih h.chunk

private theorem follow (h : Strip x 22 v) (seq : Sequence v z xs) :
    Strip (frame x (16160*(xs.length+1))) 22 z := by
  induction xs generalizing x v with
  | nil =>
    rw [Sequence] at seq
    rw [←seq]
    exact chunks h 160
  | cons u us ih =>
    rw [Sequence] at seq
    have first : Strip (frame x 16160) 22 u := seq.1 ▸ chunks h 160
    rw [List.length_cons,show 16160*(us.length+1+1)=16160+16160*(us.length+1) by omega,
      Ruler.add]
    exact ih first seq.2

private theorem four (h : Strip x 22 (raw a b c)) :
    Strip (frame x 517120) 22 (raw (a ^^ !c) b c) := by
  have whole := follow h ((cycle a b c).sequence (blocks.length ..) (raw.bound ..))
  rw [blocks.length] at whole
  exact whole

private theorem next (a c : Bool) (m : Nat) : update a c (m+1)=(update a c m ^^ !c) := by
  have f : decide ((m+1)%2=1)=(!decide (m%2=1)) := by
    by_cases k : m%2=1
    · rw [decide_eq_true k,decide_eq_false (by omega)];rfl
    rw [decide_eq_false k,decide_eq_true (by omega)];rfl
  unfold update
  rw [f]
  cases a <;> cases c <;> cases decide (m%2=1) <;> decide

theorem travel (a b c : Bool) (m : Nat) :
    Strip (frame (source a b c) (517120*m)) 22 (raw (update a c m) b c) := by
  induction m with
  | zero =>
    rw [Nat.mul_zero,Ruler.origin,show update a c 0=a by simp [update]]
    exact source.strip ..
  | succ m ih =>
    rw [Nat.mul_succ,Ruler.add,next]
    exact four ih

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
private theorem gate (a b c : Bool) :
    evolve (trail (raw a b c) 59 ||| (stockWord <<< 22)) 9 &&& 31=atGate a b c := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem read (a b c : Bool) (m : Nat) :
    Has (frame (board a b c) (129280*(4*m)+5910)) 179 5
      (atGate (update a c m) b c) := by
  rw [board,←Ruler.add,show 58+(129280*(4*m)+5910)=517120*m+101*59+9 by omega,
    Ruler.add,Ruler.add]
  have h := chunks (travel a b c m) 59
  intro i hi
  rw [←gate,Nat.testBit_and,show 31=Rule30.Plan.Packed.ones 5 by rfl,
    Rule30.Plan.Packed.ones_bit,decide_eq_true hi,Bool.and_true]
  exact (h.slice 9 i (by decide) (by omega)).symm

end Rule30.Two.Feedback.Five.Arrival.Carry
