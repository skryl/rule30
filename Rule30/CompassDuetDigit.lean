import Rule30.CompassDuetInput

/-!
With a ternary low digit the same two headers choose different
orders of three writes. Each side now has states the other skips.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Radix (Program)
open Gray (gray)

def tri (p : Program) (c : Nat) := Radix.rank 2 (2::p) c

theorem unpack {n h : Nat} (g : n >>> 3=h) (a : (gray n).testBit 2=false) :
    n=8*h+4*(h.testBit 0).toNat+
      2*((gray n).testBit 1 ^^ h.testBit 0).toNat+
      ((gray n).testBit 0 ^^ (gray n).testBit 1 ^^ h.testBit 0).toNat := by
  have v : n.testBit 3=h.testBit 0 := by
    rw [←g,Nat.testBit_shiftRight]
  rw [Gray.bit,v] at a
  have z : n.testBit 2=h.testBit 0 :=
    (show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ a
  rw [Gray.bit,Gray.bit,←z]
  have u : n/4/2=n/8 := Nat.div_div_eq_div_mul _ _ _
  have f : n/2/2=n/4 := Nat.div_div_eq_div_mul _ _ _
  rw [Nat.shiftRight_eq_div_pow] at g
  change n/8=h at g
  have b : (n.testBit 1 ^^ n.testBit 2 ^^ n.testBit 2)=n.testBit 1 := by simp
  have c : (n.testBit 0 ^^ n.testBit 1 ^^ (n.testBit 1 ^^ n.testBit 2) ^^ n.testBit 2)=
      n.testBit 0 := (show ∀ a b c : Bool, (a ^^ b ^^ (b ^^ c) ^^ c)=a by decide) _ _ _
  rw [b,c]
  have p (i : Nat) : (i.testBit 0).toNat=i%2 := by
    rw [Nat.testBit_zero]
    by_cases e : i%2=1 <;> simp [e] <;> omega
  rw [Nat.testBit_add_one,Nat.testBit_add_one,Nat.testBit_add_one,p,p,p,f]
  omega

theorem triRank (p : Program) (x : Nat) {d : Nat} (v : d≤2) :
    tri p (3*x+d)=8*upper p x+5*((upper p x).testBit 0).toNat+d := by
  have e : tri p (3*x+d)=Radix.block 2 2 d (upper p x) :=
    Radix.splitDigit (w:=2) (by decide) (2::p) v x
  have z : Radix.sign 2 2 (upper p x)=(upper p x).testBit 0 :=
    Radix.shift 0 (fun _ => true) (upper p x) 0
  have a : (gray (tri p (3*x+d))).testBit 2=false := by
    rw [e,Radix.block,Radix.data _ _ _ _ (by decide),decide_eq_false
      (Nat.not_lt.mpr (Radix.count v 2 (upper p x)))]
  have b : tri p (3*x+d) >>> 3=upper p x := by rw [e,Radix.block,Radix.above (by decide)]
  rw [unpack b a,e,Radix.block,Radix.data _ _ _ _ (by decide),Radix.data _ _ _ _ (by decide),
    Radix.ones,z]
  have s : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases s with rfl|rfl|rfl <;> cases (upper p x).testBit 0 <;> simp <;> omega

theorem nextTri (p : Program) (c : Nat) : Radix.moves 2 (tri p c) (tri p (c+1)) :=
  Radix.step (by decide) (2::p) c

end Rule30.Rotor.Front.Pair.Compass.Duet
