import Rule30.QuickStopBinaryCut
import Rule30.CompassQueueBinaryEdge

/-! Check the entire moving band at the marked tick.
A single discrepancy between two successive clock taps
invalidates every proposed tape at every address. -/
namespace Rule30.Quick.Stop.Free.Port.Pairs
open Rotor.Front.Pair.Compass.Queue
open Port.Queue (Denied)
open Fast (Clock Top)
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)

def attempt (s : Tape) (d t e : Nat) : Row :=
  fun i => Flare.Retry.Anchor.Duet.edit (start s) d (60+↑e+↑d) t (i+↑t)

def Reject (s : Tape) (d t e : Nat) :=
  (∀ k v,Binary.parse (clock s) 2 (attempt s d t e) k v≠true) ∧
    Denied (start s) d (59+e+d)

def changed (s : Tape) (d t e : Nat) :=
  walk (walk (word s) d ^^^ 2^e) (t-d)

theorem change {s : Tape} {d t e : Nat} (p : d≤t) :
    Top (attempt s d t e) 60 (changed s d t e) := by
  let y := Flare.Copy.flip (run (start s) d) (60+↑e+↑d)
  have q : Top y (60+↑d) (walk (word s) d ^^^ 2^e) := by
    intro i
    have f := (upper s).run d i
    rw [frame] at f
    rw [show (60:Int)+↑d+↑i=60+↑i+↑d by omega]
    unfold y
    rw [Flare.Copy.flip,f,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases w : i=e
    · subst i
      rw [if_pos rfl,decide_eq_true rfl,Bool.xor_true]
    rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]
  intro i
  rw [attempt,Flare.Retry.Anchor.Duet.edit,if_neg (by omega),changed,←q.run (t-d) i,
    frame,show (60:Int)+↑d+↑i+↑(t-d)=60+↑i+↑t by omega]

private theorem edge {x y : Row} {u v : Nat} {a : Int}
    (f : Top x a u) (g : Top y a v) (h : u=v ^^^ 1) : Rightmost x y a := by
  constructor
  · have p := f 0
    have q := g 0
    rw [h,Nat.testBit_xor,Int.natCast_zero,Int.add_zero] at p
    rw [Int.natCast_zero,Int.add_zero] at q
    rw [p,q]
    cases v.testBit 0 <;> decide
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=a+↑j := ⟨(i-a).toNat,by omega⟩
  rw [f j,g j,h,Nat.testBit_xor,show (1:Nat).testBit j=false from
    Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (by omega : 1≤j) Nat.lt_two_pow_self),
    Bool.xor_false]

theorem deny {s : Tape} {d t e : Nat} (n r j q a b : Nat) (p : d≤t)
    (h : changed s d t e>>>j=(walk (word s) n>>>j) ^^^ 1)
    (f : walk (word s>>>a) (2^r)=(word s>>>a) ^^^ 1)
    (g : walk (word s>>>b) (2^(r+1))=(word s>>>b) ^^^ 1)
    (l : b<j ∧ j<a)
    (m : 2^q∣(clock s).E+n)
    (y : r<q+(Binary.capacity (clock s) 2 q+3))
    (z : Denied (start s) d (59+e+d)) : Reject s d t e := by
  have v : (clock s).row n=frame (start s) n := by
    rw [Fast.Clock.row,show (clock s).P=1 from rfl,Nat.one_mul];rfl
  have u : Binary.Broken (clock s) (attempt s d t e) n r (60+↑j) := by
    refine ⟨?_,?_,?_⟩
    · rw [v]
      exact edge ((change p).higher j) (((upper s).run n).higher j) h
    · rw [(clock s).locate ((upper s).higher b) (r+1)
        (by rw [show (clock s).P=1 from rfl,Nat.one_mul];exact g)]
      omega
    rw [(clock s).locate ((upper s).higher a) r
      (by rw [show (clock s).P=1 from rfl,Nat.one_mul];exact f)]
    omega
  exact ⟨Binary.reject u m y,z⟩

end Rule30.Quick.Stop.Free.Port.Pairs
