import Rule30.LampEchoBand

/-!
A concrete family of OR programs. The first operand is one. The
second is unrestricted, as is every bit of the appended suffix.
The protected prefix is evaluated by the kernel on two short
expressions for the original tiled transmitter.
-/
namespace Rule30.Quick.LampEcho

open Seven.Jump (mask select)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 5000

def tile : Nat := 0x2887*((2^4275-1)/(2^15-1))
def payload (g : Fin 16) (a b : Bool) := ((tile ^^^ (mask (select g) a b <<< 915)) >>> 1)%2^4267

private theorem tileBit (i : Nat) (l : i<4275) : tile.testBit i=(0x2887:Nat).testBit (i%15) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<15
    · have e : tile%2^15=0x2887 := by decide +kernel
      rw [Nat.mod_eq_of_lt h,←e,Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and]
    have e : (tile >>> 15)%2^4260=tile%2^4260 := by decide +kernel
    have z := congrArg (fun x : Nat => x.testBit (i-15)) e
    dsimp only at z
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true (by omega : i-15<4260),
      Bool.true_and,Bool.true_and,Nat.testBit_shiftRight,show 15+(i-15)=i by omega] at z
    rw [z,ih (i-15) (by omega) (by omega),show (i-15)%15=i%15 by omega]

theorem fits (g : Fin 16) (a b : Bool) (u : Nat) :
    Agree (LampRelay.load 0 g a b u) (payload g a b) (Seven.Jump.time 0+25) := by
  intro i l
  rw [LampRelay.load,Seven.Jump.word_bit,if_pos l,payload,Nat.testBit_mod_two_pow,
    decide_eq_true (show i<4267 from l),Bool.true_and,Nat.testBit_shiftRight,Nat.testBit_xor,
    Nat.testBit_shiftLeft,tileBit (1+i) (by change i<4267 at l;omega)]
  rw [Seven.Jump.source,Seven.launch,Seven.signal,Seven.base,
    show Seven.offset 60 0=915 by decide,
    show ((1+(i:Int))%15).toNat=(1+i)%15 by omega]
  change ((0x2887:Nat).testBit _ ^^ _) = _
  split
  · rw [decide_eq_false (by omega : ¬915≤1+i),Bool.false_and]
  rw [decide_eq_true (by omega : 915≤1+i),Bool.true_and,
    show (1+↑i-(↑(915:Nat):Int)).toNat=1+i-915 by omega]

def result (b : Bool) : Nat :=
  if b then 0xbdd589b7996fa3b951978724de12ba063c648388 else 0x6827d3104f7828f28536c83274093d7060a88388

private theorem table : ∀ b : Bool, ((LampRelay.route 0 (payload 14 true b) >>> 13)%2^160)=result b :=
  by decide +kernel

def memory (b : Bool) (u : Nat) := LampRelay.memory 0 14 true b u
def input (b : Bool) (u : Nat) := LampRelay.input 0 14 true b u

theorem accepts (b : Bool) : Program.value 14 true b=true := by cases b <;> decide

theorem headword (b : Bool) (u : Nat) : Agree (memory b u) (result b) 160 := by
  have h := suffix 0 14 true b u (fits 14 true b u)
  rw [show LampRelay.station (LampRelay.choice 14 true b)=13 by cases b <;> decide] at h
  intro i l
  rw [←table b,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact h i (by omega)

theorem current (b : Bool) (u t : Nat) :
    run (input b u) (4263+t)=run (row (memory b u)) t := by
  rw [input,LampRelay.input,←LampRelay.shift,(LampRelay.agrees _ _ _).mpr (accepts b)]
  exact LampRelay.active 0 14 true b u t

end Rule30.Quick.LampEcho
