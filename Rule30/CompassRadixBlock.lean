import Rule30.CompassRadixField

/-!
At width w a block has w+1 Gray records. Read low to high.
It contains k ones, then m+1−k zeros, then w−m ones. The final
zero gives the programmed maximum m. The binary bit at that
zero selects the orientation of the current digit.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix
open Gray (gray)

def cap (w m h : Nat) := join (w-m) (fun _ => true) h
def sign (w m h : Nat) := (cap w m h).testBit 0
def ones (w m d h : Nat) := if sign w m h then m-d else d
def field (w m k h : Nat) := join (m+1) (fun i => decide (i<k)) (cap w m h)
def block (w m d h : Nat) := field w m (ones w m d h) h

theorem data (w m k h : Nat) {i : Nat} (u : i≤m) :
    (gray (field w m k h)).testBit i=decide (i<k) :=
  low _ _ _ (by omega)

theorem mask (w m k h : Nat) {i : Nat} (a : m<i) (b : i≤w) :
    (gray (field w m k h)).testBit i=true := by
  rw [field,show i=m+1+(i-(m+1)) by omega,high,cap,low _ _ _ (by omega)]

theorem rest {w m : Nat} (a : m≤w) (k h i : Nat) :
    (gray (field w m k h)).testBit (w+1+i)=(gray h).testBit i := by
  rw [field,show w+1+i=m+1+(w-m+i) by omega,high,cap,high]

theorem raise {w m : Nat} (a : m≤w) (k h i : Nat) :
    (field w m k h).testBit (w+1+i)=h.testBit i := by
  rw [field,show w+1+i=m+1+(w-m+i) by omega,shift,cap,shift]

theorem above {w m : Nat} (a : m≤w) (k h : Nat) :
    field w m k h >>> (w+1)=h :=
  Nat.eq_of_testBit_eq fun i => by rw [Nat.testBit_shiftRight,raise a]

theorem edge {m k i : Nat} (a : k≤i) (b : i≤m+1) (w h : Nat) :
    (field w m k h).testBit i=sign w m h := by
  have e (r i : Nat) (u : k≤i) (p : i+r=m+1) :
      (field w m k h).testBit i=sign w m h := by
    induction r generalizing i with
    | zero =>
      rw [field,show i=m+1+0 by omega,shift];rfl
    | succ r ih =>
      have t := data w m k h (i:=i) (by omega)
      rw [Gray.bit,ih (i+1) (by omega) (by omega),decide_eq_false (by omega)] at t
      exact (show ∀ x y : Bool, (x ^^ y)=false → x=y by decide) _ _ t
  exact e (m+1-i) i a (by omega)

theorem before {m k i : Nat} (a : k≤m) (b : i+1=k) (w h : Nat) :
    (field w m k h).testBit i=(!sign w m h) := by
  have t := data w m k h (i:=i) (by omega)
  rw [Gray.bit,edge (i:=i+1) (by omega) (by omega),decide_eq_true (by omega)] at t
  exact (show ∀ x y : Bool, (x ^^ y)=true → x=(!y) by decide) _ _ t

theorem reversed {h v : Nat} (p : v.testBit 0=(!h.testBit 0)) (w m : Nat) :
    sign w m v=(!sign w m h) :=
  reverse _ _ p (Nat.zero_le _)

theorem width (w : Nat) : block w w 0 0=0 := by
  have g : cap w w 0=0 := by
    rw [cap,Nat.sub_self];exact remove 0 (fun _ => true) 0
  rw [block,ones,sign,g,if_neg (by decide),field,g]
  simp only [Nat.not_lt_zero,decide_false]
  exact blank _

end Rule30.Rotor.Front.Pair.Compass.Radix
