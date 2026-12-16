import Rule30.TideRegisterLink

/-! Connect the packed transition certificate with a row-level
lossy link. The eastern neighbor of the 36-bit invariant is free. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register.Retry
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)

open Rule30.Penta.Match.Tide renaming Lane → TapeLane, Drives → Driven
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {x y : Row} {n t u k d : Nat} {b : Bool}
open Rule30.TideKernel.Watch (tone mode tick wide decode lowWide admitWide nextWide sameWide
  readWide writeWide quietHigh retrieve erase readback)
open Center.Reverse renaming word → wrd
open Rule30.TideKernel.Watch.RepeatPort (symbol)
open DoubleRelay.Bobbin.Track
variable {z : Row}
variable {s : Wire} {m : Movie}

def bits (x : Row) := wrd x 6 37

def advance (m : Movie) (t : Nat) :=
  Rule30.TideKernel.Watch.tick t (bits (m t))

theorem nextWindow (x : Row) :
    wrd (Rule30.step x) 6 36=
      Rule30.TideKernel.cycleBit (wrd x 6 37) (x 5).toNat%2^36 := by
  let v := wrd x 6 37
  have h (i : Nat) (l : i<37) : x (6+↑i)=v.testBit i := (Center.word_bit _ _ l).symm
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<36
  · rw [Center.word_bit _ _ l,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
    change Rule30.step x (6+↑i)=
      (((v <<< 1) ||| (x 5).toNat) ^^^ (v ||| (v >>> 1))).testBit i
    rw [Rule30.step,localRule,Nat.testBit_xor,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_or,Nat.testBit_shiftRight,
      h i (by omega),show 6+↑i+1=(6:Int)+↑(1+i:Nat) by omega,h _ (by omega)]
    cases i with
    | zero =>
      rw [show (6:Int)+↑(0:Nat)-1=5 by decide]
      cases x 5 <;> rfl
    | succ i =>
      rw [show (6:Int)+↑(i+1:Nat)-1=6+↑i by omega,h i (by omega)]
      have z : (x 5).toNat<2^(i+1) := by
        have : 2^1≤2^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
        cases x 5 <;> simp <;> omega
      rw [Nat.testBit_lt_two_pow z,Bool.or_false,decide_eq_true (by omega : i+1≥1)]
      simp
  have m := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt l)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) m),
      Nat.testBit_mod_two_pow,decide_eq_false l,Bool.false_and]


theorem Link.raw (h : Link s m) (l : 374≤t) {i : Nat} (d : i<36) :
    Rule30.step (m t) (6+↑i)=(advance m t).testBit i := by
  rw [←Center.word_bit (Rule30.step (m t)) 6 d,nextWindow,h.drive l,Nat.testBit_mod_two_pow,
    decide_eq_true d,Bool.true_and]
  rfl

theorem Link.absent (h : Link s m) (l : 374≤t) (e : inputAt s (t+1)=none) :
    bits (m (t+1))%2^36=advance m t%2^36 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases d : i<36
  · rw [bits,Center.word_bit _ _ (by omega : i<37),h.next _ l _ (by omega),e,patch,h.raw l d]
  rw [decide_eq_false d,Bool.false_and,Bool.false_and]

theorem Link.present (h : Link s m) (l : 374≤t) (e : inputAt s (t+1)=some b) :
    bits (m (t+1))%2^35=Rule30.TideKernel.Watch.RepeatPort.replace (advance m t) b := by
  unfold Rule30.TideKernel.Watch.RepeatPort.replace
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases d : i<35
  · rw [Nat.testBit_mod_two_pow,decide_eq_true d,Bool.true_and,bits,
      Center.word_bit _ _ (by omega : i<37),h.next _ l _ (by omega),e,patch,
      Nat.add_comm (_%2^27),Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide : 0<2^27))]
    dsimp only
    by_cases k : i<27
    · rw [if_neg (by omega),if_pos k,Nat.testBit_mod_two_pow,decide_eq_true k,
        Bool.true_and,h.raw l (by omega)]
    rw [if_pos (by omega),if_neg k,show ((6:Int)+↑i-33).toNat=i-27 by omega]
  have q := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt d)
  have g : symbol b<256 := by cases b <;> decide
  rw [Nat.testBit_mod_two_pow,decide_eq_false d,Bool.false_and,
    Nat.testBit_lt_two_pow (by omega : advance m t%2^27+2^27*symbol b<2^i)]

theorem Link.initial (h : Link s m) : wide 374 (bits (m 374))=true := by
  apply Eq.trans _ (ready untouched (by decide : 374≤374))
  apply sameWide
  have g : m 374=tape (plan false false false) 374 := by
    rw [h.start _ (by decide),tape,natural _ _ inactive]
  rw [g]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases l : i<36
  · rw [bits,Center.word_bit _ _ (by omega : i<37),packedAt untouched _ i]
  rw [decide_eq_false l,Bool.false_and,Bool.false_and]

def output (m : Movie) (n : Nat) := m n 6

theorem lowBit (m : Movie) (n : Nat) : output m n=(bits (m n)).testBit 0 := by
  rw [bits,Center.word_bit _ _ (by decide : 0<37)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register.Retry
