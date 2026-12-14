import Rule30.Quad.CommandMachine

/-!
A restriction on postinitial operands. When the previous output
was zero, the next data bit is zero. On the three possible pairs,
implication is equality and erase is exclusive-or. The unrestricted
truth tables still apply to the first visit or a substitution.
-/
namespace Rule30.Quad.Command
open Motion (Left Tape)
open Center.Masks (repeatBlock repeat_bit zeroes zeroes_bit)
open Center.Cycle (Member)
open Center.Reverse (word short)
open ReturnMemory (Out)

private def liftMask := repeatBlock 8192 (ReturnMemory.outgoing true) 4

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
private theorem verified :
    liftMask &&& Motion.scan 17 (zeroes 17 6) recover=liftMask := by decide +kernel

variable {x : Row} {v : Tape} {P : Program} {p : Bool} {op : Op}

private theorem low (x : Row) : word x 1 17 % (2^13)=word x 1 13 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases lt : i<13
  · rw [decide_eq_true lt,Bool.true_and,Center.word_bit _ _ lt,Center.word_bit _ _ (by omega)]
  rw [decide_eq_false lt,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem narrow (l : Left x 0 (head v)) (r : Out x 0 true) :
    run x 27 7=false := by
  have m : Member x 0 17 liftMask := by
    rw [Member,Int.zero_add,liftMask,repeat_bit,low x,
      decide_eq_true (show word x 1 17<8192*2^4 from short _ _ _),Bool.true_and]
    exact r
  have z := Motion.Left.execute (qs:=recover) (y:=v) l (by decide : 0<17)
    (Motion.restrict m verified)
  have a : Member (run x 27) 0 17 (zeroes 17 6) := z.2
  have e : (word (run x 27) (0+1) 17).testBit 6=run x 27 7 := by
    exact Center.word_bit (run x 27) 1 (show 6<17 by decide)
  rw [Member,zeroes_bit (by decide) (short _ _ _),e] at a
  simpa using a

theorem Read.off (h : Read x v) (z : x 1=false) : port x 7=false := by
  have i := Adapter.input (j:=1) h
  have m := Compact.processor.execute (v:=plan v) (b:=x 1) i
  change Left (run (run x 10) 17) (-21) (plan v) ∧
    Out (run (run x 10) 17) (-21) (!(x 1)) at m
  have u := m.2.advance (y:=head v) (k:=21) m.1 (top v)
  rw [z,Bool.not_false] at u
  have a := narrow (v:=v) u.1 u.2
  rw [←run_add,←run_add,←run_add] at a
  exact a

theorem correlated (h : Input x P.wire p) (n : Nat) :
    prior x (n+1)=false → data x (n+1)=false := by
  rw [(computer h n).2]
  intro e
  have a := (live h n).off e
  rw [port,←run_add,show n*272+8+264=(n+1)*272 by omega] at a
  exact a

def observed (q : Op) (b d : Bool) := match q with
  | .erase => b ^^ d
  | .both => d
  | .nand => !d
  | .imply => !(b ^^ d)
  | a => apply a b d

theorem after (h : Input x P.wire p) (n : Nat) :
    result x (n+1)=observed (current P (n+1)).op (prior x (n+1)) (data x (n+1)) := by
  rw [(computer h _).1]
  have z := correlated h n
  revert z
  generalize (current P (n+1)).op=q
  generalize prior x (n+1)=b
  generalize data x (n+1)=d
  cases q <;> cases b <;> cases d <;> decide

end Rule30.Quad.Command
