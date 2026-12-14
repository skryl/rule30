import Rule30.Quad.Growth

/-!
Sixteen ticks after a true carrier, sites 1 through 14 are fixed.
The entire next read, including the detector and returned carrier,
uses just site 15 as input. Its right exterior is wholly unrestricted.
-/
namespace Rule30.Quad.Tap
open Compact (AtRead processor)
open Station (Ready)
open Center Center.Masks Center.Cycle Center.Reverse
open Motion (Left)
open Packet (Has)

def pulse := Motion.words 16 0xfff5 0
def listen := Motion.words 19 0x7e017 0x1f00
def wire := Motion.code (Adapter.entry (Compact.driver.run Compact.plan)) listen
def pre := 0x24a

structure Window (x : Row) : Prop where
  left : Left x 0 wire
  front : Has x 1 14 pre

private def lifted := repeatBlock 8192 (ReturnMemory.outgoing true) 4
private def lock := repeatBlock 16384 (2^pre) 3
def group (b : Bool) := 2^(pre+16384*b.toNat)

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

private theorem exposure_check :
    lifted &&& Motion.scan 17 lock pulse=lifted := by decide +kernel

theorem read_check (b : Bool) :
    group b &&& Motion.scan 15 (mask 15 false (!b)) listen=group b :=
  by decide +revert +kernel

variable {x y : Row} {b : Bool}

private theorem low (x : Row) (n m : Nat) (le : m≤n) :
    word x 1 n % (2^m)=word x 1 m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases lt : i<m
  · rw [decide_eq_true lt,Bool.true_and,word_bit _ _ lt,word_bit _ _ (by omega)]
  rw [decide_eq_false lt,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem expose (h : Ready x processor true) : Window (run x 16) := by
  have v := h.left
  rw [←Station.fixed] at v
  have q : Left x 0 (Motion.code wire pulse) := v
  have r : Member x 0 17 lifted := by
    rw [Member,Int.zero_add,lifted,repeat_bit,low x 17 13 (by decide),
      decide_eq_true (show word x 1 17<8192*2^4 from short _ _ _),Bool.true_and]
    exact h.data
  have m := q.execute (by decide : 0<17) (Motion.restrict r exposure_check)
  have z : Member (run x 16) 0 17 lock := m.2
  rw [Member,Int.zero_add,lock,repeat_bit,Bool.and_eq_true,
    low _ 17 14 (by decide),Nat.testBit_two_pow,decide_eq_true_eq] at z
  refine ⟨m.1,?_⟩
  intro i hi
  have e : word (run x 16) 1 14=pre := (of_decide_eq_true z.2).symm
  rw [←e,word_bit _ _ hi]

theorem member (w : Window x) : Member x 0 15 (group (x 15)) := by
  have e : word x 1 15=pre+16384*(x 15).toNat := by
    have first : word x 1 14=pre := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases lt : i<14
      · rw [word_bit _ _ lt,w.front i lt]
      have p := Nat.pow_le_pow_right (show 0<2 by decide) (show 14≤i by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) p),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show pre<2^14 by decide) p)]
    have a : word x 1 15 % 16384=pre := (low x 15 14 (by decide)).trans first
    have c : (word x 1 15).testBit 14=x 15 := word_bit x 1 (show 14<15 by decide)
    rw [Nat.testBit_to_div_mod,show 2^14=16384 by decide] at c
    have d : word x 1 15<32768 := short _ _ _
    cases z : x 15 <;> rw [z] at c <;> simp at c ⊢ <;> omega
  rw [Member,Int.zero_add,e,group,Nat.testBit_two_pow,decide_eq_true_eq]

theorem Window.read (w : Window x) :
    AtRead (run x 19) ∧ run x 19 1=(!(x 15)) := by
  have d := w.left.execute (by decide : 0<15) (Motion.restrict (member w) (read_check _))
  have h : Member (run x 19) 0 15 (mask 15 false (!(x 15))) := d.2
  have e : (word (run x 19) (0+1) 15).testBit 0=run x 19 1 := by
    simpa using word_bit (run x 19) (0+1) (show 0<15 by decide)
  refine ⟨d.1,?_⟩
  cases v : x 15 <;> rw [v] at h <;>
    simp only [Member,mask,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,
      full_bit,decide_eq_true (short _ _ _),zeroes_bit (show 0<15 by decide)
      (short _ _ _),Nat.testBit_xor,e] at h <;> simpa using h

theorem Window.report (w : Window x) :
    Compact.alarm.fires (run x 19) ↔ x 15=false := by
  rw [Compact.fires,and_iff_right w.read.1.marker,w.read.2]
  simp

theorem Window.replace (w : Window x) (agree : ∀ i<15, y i=x i) : Window y := by
  constructor
  · intro i
    rw [agree _ (by omega)]
    exact w.left i
  intro i hi
  rw [agree _ (by omega)]
  exact w.front i hi

end Rule30.Quad.Tap
