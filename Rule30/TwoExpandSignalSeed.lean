import Rule30.TwoExpandSignalGain
import Rule30.TwoExpandTail

/-! A single effective installer. The selected commands can depend
on the input. Both periodic tails and the detector remain fixed. -/
namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

open Center.Reverse Center.Cycle

def clock : Scripted → Nat
  | [] => 358
  | a::r => clock r + (cmd a).ticks

def size (r : Scripted) := 296+144*clock r

theorem add_command (e : Tailed y (296+144*k)) (a : Mode) :
    Tailed ((cmd a).load y) (296+144*(k+(cmd a).ticks)) := by
  have u := Road.legTail e (.bend (gate a) 15)
  rw [Nat.mul_add,←Nat.add_assoc,show 144*(cmd a).ticks=(Road.Leg.bend (gate a) 15).width
    by cases a <;> rfl]
  exact u

theorem western (r : Scripted) : Tailed (preload r) (size r) := by
  unfold size
  induction r with
  | nil =>
    have e : Tailed destination (296+144*0) := fun _ => rfl
    exact add_command (add_command e .hold) .hold
  | cons a r ih => exact add_command ih a

def seed (r : Scripted) : Row := fun i =>
  if i≤0 then preload r (-i).toNat
  else if i≤13 then (87:Nat).testBit (i-1).toNat else false

private theorem input_word (r : Scripted) : Center.Reverse.word (seed r) 1 13 = 87 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<13
  · rw [Center.word_bit _ _ h,seed,if_neg (by omega : ¬(1:Int)+i≤0),
      if_pos (by omega : (1:Int)+i≤13),show ((1:Int)+i-1).toNat=i by omega]
  have a := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt h)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) a),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 87<2^13) a)]

theorem prepared (r : Scripted) : Live (seed r) 0 true (preload r) := by
  constructor
  · intro i
    simp [seed]
  unfold In Member
  rw [Int.zero_add,input_word]
  decide +kernel

def encoding (plan : List Bool → Scripted) : Encoding where
  left := Latched.encode.left
  right := ⟨[false],by decide⟩
  start w := 1-↑(size (plan w))
  data w := List.ofFn fun i : Fin (size (plan w)+13) =>
    seed (plan w) (1-↑(size (plan w))+i.val)

theorem physical (plan : List Bool → Scripted) (w : List Bool) :
    (encoding plan).row w=seed (plan w) := by
  funext i
  simp only [Encoding.row,encoding,List.length_ofFn]
  have l : 1≤size (plan w) := by unfold size;omega
  split
  · rename_i h
    rw [Latched.left_at,←western (plan w)]
    simp only [seed,if_pos (by omega : i≤0)]
    congr 1;omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1;omega
  simp [Period.read,seed,if_neg (by omega : ¬i≤0),if_neg (by omega : ¬i≤13)]

theorem exact_time {Q : Type} (op : Order Q) (q : Q) (w : List Bool) (t : Nat) :
    alarm.fires (run ((encoding fun u => instruction (u.length+1) op).row w) t) ↔
      t=scale*((op.apply (q,w.length+1)).2-(w.length+1)) := by
  rw [physical]
  exact event op q (by omega : 0<w.length+1) (prepared _) t

end Rule30.Two.Expand.Signal
