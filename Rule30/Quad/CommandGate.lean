import Rule30.Quad.Command

/-!
One instruction restores the entire five-cell guard, writes its
answer in complemented form at site 6 and leaves site 7 available
for the next instruction. Everything after site 7 remains physical
Rule 30 data throughout.
-/
namespace Rule30.Quad.Command
open Motion (Tape Left)
open Compact (processor driver)
open ReturnMemory (Out)
open Center.Cycle (Member mask)
open Center.Masks (repeat_bit full_bit zeroes_bit)
open Center.Reverse (word short)

variable {x y : Row} {p q : Bool} {v : Tape} {op : Op}

theorem Input.guard (h : Input x v p) : word x 1 13 % 64=32*(!p).toNat := by
  have e := h.low
  rw [Member,Int.zero_add,active,repeat_bit,Bool.and_eq_true,
    Nat.testBit_two_pow,decide_eq_true_eq] at e
  exact (of_decide_eq_true e.2).symm

theorem Input.digits (h : Input x v p) {i : Nat} (lt : i<6) :
    x (1+↑i)=(if i=5 then !p else false) := by
  have a := congrArg (fun w : Nat => w.testBit i) h.guard
  change (word x 1 13 % 2^6).testBit i=(32*(!p).toNat).testBit i at a
  rw [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and,
    Center.word_bit _ _ (show i<13 by omega)] at a
  rw [a]
  have e : ∀ b : Bool, ∀ j : Fin 6, (32*(!b).toNat).testBit j.val=
      (if j.val=5 then !b else false) := by decide
  exact e p ⟨i,lt⟩

theorem Input.data (h : Input x v p) : x 6=(!p) := h.digits (i:=5) (by decide)

theorem make (l : Left x 0 v) (d : x 6=(!p))
    (g : ∀ j : Int, 1≤j → j<6 → x j=false) : Input x v p := by
  have low : word x 1 13 % 2^6=32*(!p).toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases e : i<6
    · rw [decide_eq_true e,Bool.true_and,Center.word_bit _ _ (show i<13 by omega)]
      by_cases h : i=5
      · rw [h,show (1:Int)+↑(5:Nat)=6 by decide,d];cases p <;> decide
      rw [g _ (by omega) (by omega)]
      have c : ∀ b : Bool, ∀ j : Fin 5, (32*(!b).toNat).testBit j.val=false := by decide
      exact (c p ⟨i,by omega⟩).symm
    have s : 32*(!p).toNat<2^6 := by cases p <;> decide
    rw [decide_eq_false e,Bool.false_and,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le s (Nat.pow_le_pow_right (by decide) (by omega)))]
  refine ⟨l,?_⟩
  rw [Member,Int.zero_add,active,repeat_bit,decide_eq_true
    (show word x 1 13<64*2^7 from short _ _ _),Bool.true_and,Nat.testBit_two_pow,
    decide_eq_true_eq]
  exact of_decide_eq_true (decide_eq_true (show 32*(!p).toNat=word x 1 13%64 from low.symm))

theorem Input.inputs (h : Input x v p) : Member x 0 13 (pins p (x 7)) := by
  have e := h.guard
  have c : (word x 1 13).testBit 6=x 7 := Center.word_bit x 1 (show 6<13 by decide)
  rw [Nat.testBit_to_div_mod,show 2^6=64 by decide] at c
  have d : word x 1 13%128=32*(!p).toNat+64*(x 7).toNat := by
    cases a : x 7 <;> rw [a] at c <;> simp at c ⊢ <;> omega
  rw [Member,Int.zero_add,pins,repeat_bit,decide_eq_true
    (show word x 1 13<128*2^6 from short _ _ _),Bool.true_and,d,Nat.testBit_two_pow,
    decide_eq_true_eq]

theorem Input.run8 (h : Input x (controller op v) p) :
    Left (run x 8) 0 (sensor v) ∧ run x 8 1=apply op p (x 7) := by
  have r := Motion.Left.execute (qs:=issue op) (y:=sensor v) h.left (by decide : 0<13)
    (Motion.restrict h.inputs (test _ _ _))
  rw [length] at r
  refine ⟨r.1,?_⟩
  have d := r.2
  have e : (word (run x 8) (0+1) 13).testBit 0=run x 8 1 := by
    simpa using Center.word_bit (run x 8) (0+1) (show 0<13 by decide)
  cases z : apply op p (x 7) <;> rw [z] at d <;>
    simp only [Member,mask,Bool.false_eq_true,if_true,if_false,Nat.testBit_xor,
      full_bit,decide_eq_true (short _ _ _),zeroes_bit (show 0<13 by decide) (short _ _ _),e]
      at d <;> simpa using d

theorem Input.enter (h : Input x (controller op v) p) :
    Loop.Live (run x 18) (-23) (Adapter.sample (apply op p (x 7))) (driver.run (plan v)) := by
  have i := Adapter.input (j:=1) h.run8.1
  rw [h.run8.2,←run_add] at i
  exact i

theorem Input.depart (h : Input x (controller op v) p) :
    Left (run x 35) (-21) (plan v) ∧ Out (run x 35) (-21) (!(apply op p (x 7))) := by
  have m := processor.execute (v:=plan v) h.enter
  change Left (run (run x 18) 17) (-21) (plan v) ∧
    Out (run (run x 18) 17) (-21) (!(apply op p (x 7))) at m
  rwa [←run_add] at m

theorem Input.round (h : Input x (controller op v) p) :
    Input (run x 272) v (apply op p (x 7)) := by
  have r := h.depart.2.advance (y:=head v) (k:=21) h.depart.1 (top v)
  rw [←run_add] at r
  have a := arrive (p:=apply op p (x 7)) r.1 r.2
  rw [←run_add] at a
  exact a

end Rule30.Quad.Command
