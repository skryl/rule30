import Rule30.RawSensor

namespace Rule30.Sensor
open Motion ReturnMemory Center Center.Cycle Center.Reverse Center.Masks

def test (w : Nat) : Bool := ![19,37,51,69,83,101,115].contains w
def event (x : Row) (j : Int) := test (word x (j+1) 7)

private def localMask (b : Bool) : Nat :=
  if b then 0xfff7ffdffff7ffdffff7ffdffff7ffff else 0x80020000800200008002000080000

private theorem value : ∀ i : Fin 128, (localMask (test i.val)).testBit i.val=true :=
  by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
private theorem check : ∀ b c : Bool,
    let m := outgoing b &&& repeatBlock 128 (localMask c) 6
    m &&& scan 13 (mask 13 false c) expose=m := by decide +kernel

variable {x : Row} {j : Int} {y : Tape} {b : Bool}

theorem sample_eq (p : Left x j (sensor y)) (d : Out x j b) : sample x j=event x j := by
  let v := event x j
  have eq : word x (j+1) 13%128=word x (j+1) 7 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show 128=2^7 by rfl,Nat.testBit_mod_two_pow]
    by_cases lt : i<7
    · rw [word_bit _ _ lt,decide_eq_true lt,Bool.true_and,word_bit _ _ (by omega)]
    rw [decide_eq_false lt,Bool.false_and,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (short _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]
  have m : Member x j 13 (outgoing b &&& repeatBlock 128 (localMask v) 6) := by
    rw [Member,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨d,?_⟩
    rw [repeat_bit,eq,decide_eq_true (show word x (j+1) 13<128*2^6 from short _ _ 13),
      Bool.true_and]
    exact value ⟨_,short _ _ 7⟩
  have h : Member (run x 6) j 13 (mask 13 false v) :=
    (p.execute (by decide : 0<13) (restrict m (check b v))).2
  have a : (word (run x 6) (j+1) 13).testBit 0=run x 6 (j+1) := by
    simpa using word_bit (run x 6) (j+1) (show 0<13 by decide)
  change run x 6 (j+1)=v
  unfold Member at h
  generalize v=c at h ⊢
  cases c <;> simp only [mask,if_true,if_false,Bool.false_eq_true,full_bit,
    decide_eq_true (short _ _ _),zeroes_bit (show 0<13 by decide) (short _ _ _),
    Nat.testBit_xor,a] at h <;> simpa using h

end Rule30.Sensor
