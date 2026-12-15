import Rule30.DoubleTapeReceiverMux

/-! A packed pass through the periodic boundary. The 2048 lanes
represent all choices of the upper eleven cells. The five cells
below them are parameters, allowing an exact transition check on
the next five even when the higher half-line is arbitrary. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm.Lanes
open Rule30.Plan.Packed
open Center.Masks (zeroes zeroes_bit)
set_option Elab.async false

def solid (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => join 2048 n (solid w n) (if w.testBit n then ones 2048 else 0)

def upper : Nat → Nat
  | 0 => 0
  | n+1 => join 2048 n (upper n) (zeroes 11 n ^^^ ones 2048)

def seed (h : Nat) := join 2048 25 (solid (618976 ||| (h <<< 20)) 25) (upper 11)

def advance (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => advance (update 2048 z) t

def block (z k n : Nat) := (z >>> (2048*k)) &&& ones (2048*n)

/-- Accept precisely the lanes whose n-bit output belongs to r. -/
def accepts (z r : Nat) : Nat → Nat
  | 0 => if r.testBit 0 then ones 2048 else 0
  | n+1 =>
    let high := block z n 1
    (high &&& accepts z (r >>> 2^n) n) |||
      ((high ^^^ ones 2048) &&& accepts z r n)

def View (x : Row) (a : Int) (m z n : Nat) :=
  ∀ i<n, bit 2048 z i m=x (a+i)

variable {x : Row} {a : Int} {m z w n i k t : Nat}

theorem solid_bit (hm : m<2048) (hi : i<n) :
    bit 2048 (solid w n) i m = w.testBit i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [solid]
    by_cases lt : i<n
    · rw [join_left hm lt]
      exact ih lt
    rw [show i=n by omega,join_right (by omega),Nat.sub_self]
    cases e : w.testBit n <;> simp [bit,e,hm]

private theorem upper_bit (hm : m<2048) (hi : i<n) (hn : n≤11) :
    bit 2048 (upper n) i m=m.testBit i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upper]
    by_cases lt : i<n
    · rw [join_left hm lt]
      exact ih lt (by omega)
    rw [show i=n by omega,join_right (by omega),Nat.sub_self,bit,Nat.mul_zero,Nat.zero_add,
      Nat.testBit_xor,zeroes_bit (by omega) hm,ones_bit,decide_eq_true hm]
    cases m.testBit n <;> rfl

theorem start {h : Nat} (hm : m<2048)
    (low : Fits x a 25 (618976 ||| (h <<< 20)))
    (top : Fits x (a+25) 11 m) : View x a m (seed h) 36 := by
  intro i hi
  unfold seed
  by_cases lt : i<25
  · rw [join_left hm lt,solid_bit hm lt,low i lt]
  rw [join_right (by omega),upper_bit hm (by omega) (by decide),
    show a+↑i=a+25+↑(i-25:Nat) by omega,top _ (by omega)]

theorem View.after (h : View x a m z (n+2*t)) :
    View (run x t) (a+t) m (advance z t) n := by
  induction t generalizing x a z with
  | zero => simpa [run,advance] using h
  | succ t ih =>
    rw [advance,show t+1=1+t by omega,run_add,show a+↑(1+t:Nat)=a+1+t by omega]
    apply ih
    intro i hi
    rw [update_bit,h i (by omega),h _ (by omega),h _ (by omega)]
    change _=Rule30.step x _
    rw [Rule30.step,show a+1+i-1=a+i by omega,show a+1+i=a+↑(i+1:Nat) by omega,
      show a+↑(i+1:Nat)+1=a+↑(i+2:Nat) by omega]

theorem block_bit (hm : m<2048) (hi : i<n) :
    bit 2048 (block z k n) i m=bit 2048 z (k+i) m := by
  have fit : 2048*i+m<2048*n := by omega
  simp only [block,bit,Nat.testBit_and,ones_bit,Nat.testBit_shiftRight,
    decide_eq_true fit,Bool.and_true,Nat.mul_add,Nat.add_assoc]

theorem accepts_bit (hm : m<2048) (r : Nat)
    (h : ∀ i<n, bit 2048 z i m=w.testBit i) :
    (accepts z r n).testBit m=r.testBit (w%2^n) := by
  induction n generalizing r with
  | zero =>
    rw [accepts,Nat.pow_zero,Nat.mod_one]
    cases e : r.testBit 0 <;> simp [e,hm]
  | succ n ih =>
    have u : (block z n 1).testBit m=w.testBit n := by
      have v := block_bit (z:=z) (k:=n) hm (show 0<1 by decide)
      simpa only [bit,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using v.trans
        (h (n+0) (by omega))
    have e (r : Nat) := ih r (fun i hi => h i (by omega))
    simp only [accepts,Nat.testBit_or,Nat.testBit_and,u,e,Nat.testBit_xor,ones_bit,
      decide_eq_true hm,Nat.testBit_shiftRight,Nat.mod_pow_succ,
      Nat.testBit_to_div_mod (x:=w) (i:=n)]
    rcases Nat.mod_two_eq_zero_or_one (w/2^n) with a|a <;> simp [a,Nat.add_comm]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm.Lanes
