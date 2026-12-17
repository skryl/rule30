import Rule30.HiddenBeaconGate

/-!
The same physical site first displays XOR, later AND.
A single diagnostic edit of that XOR changes at least one of
two later arithmetic sites on every input.
-/
namespace Rule30.HiddenBeacon
open HiddenTile
open Ruler (frame)

def first (a b : Bool) : Nat :=
  0x27bdc169ef7 ^^^ (a.toNat <<< 16) ^^^ ((b.toNat*0x540) <<< 16)

def walk : Nat → Nat → Nat
  | 0,z => z
  | n+1,z => tick (walk n z)

def middle (a b c : Bool) := walk 8 (first a b) ^^^ (c.toNat <<< 16)

def observe (s : Int) (a b c : Bool) : Row :=
  let z := run (gate s a b) 8
  if c then flip (s+8) z else z

theorem cone (s : Int) (a b : Bool) :
    Strip (gate s a b) (s-16) 43 (first a b) := by
  have localBits : ∀ x y, ∀ i : Fin 43,
      gate 0 x y (-16+↑i.val)=(first x y).testBit i.val := by decide +kernel
  intro i hi
  rw [← show gate 0 a b (-16+↑i)=(first a b).testBit i from localBits a b ⟨_,hi⟩]
  rw [installed,installed,field,field]
  simp only [show s-16+↑i-s= -16+↑i by omega,
    show (s-16+↑i=s) ↔ (-16+↑i=(0:Int)) by omega,
    show (s-16+↑i=s+6 ∨ s-16+↑i=s+8 ∨ s-16+↑i=s+10) ↔
      (-16+↑i=(0:Int)+6 ∨ -16+↑i=(0:Int)+8 ∨ -16+↑i=(0:Int)+10) by omega,
    Int.sub_zero]

theorem rolling {x : Row} {j : Int} {m z : Nat} (g : Strip x j m z) (n : Nat) :
    Strip (run x n) (j+n) (m-2*n) (walk n z) := by
  have a : Strip (frame x n) j (m-2*n) (walk n z) := by
    induction n with
    | zero => simpa [walk,Ruler.origin]
    | succ n ih =>
      rw [walk,show m-2*(n+1)=m-2*n-2 by omega]
      exact ih.next
  intro i hi
  rw [show j+↑n+↑i=j+↑i+↑n by omega]
  exact a _ hi

theorem cut (s : Int) (a b c : Bool) :
    Strip (observe s a b c) (s-8) 27 (middle a b c) := by
  have u := rolling (cone s a b) 8
  rw [show s-16+↑(8:Nat)=s-8 by omega] at u
  intro i hi
  have e : ((c.toNat <<< 16).testBit i) = (c && decide (s-8+↑i=s+8)) := by
    have z : ∀ d : Bool, ∀ j : Fin 27, (d.toNat <<< 16).testBit j.val =
        (d && decide (j.val=16)) := by decide +kernel
    have v := z c ⟨i,hi⟩
    dsimp only at v
    simp only [v,show (i=16) ↔ s-8+↑i=s+8 by omega]
  rw [middle,Nat.testBit_xor,e,←u _ hi]
  cases c <;> simp [observe,flip]

theorem values : ∀ a b : Bool, ∀ c : Bool,
    (middle a b c).testBit 16=((a ^^ b) ^^ c) ∧
    (walk 4 (middle a b c)).testBit 12=((a && b) ^^ (c && !b)) ∧
    (walk 5 (middle a b c)).testBit 15=(!(a && b) ^^ (c && b)) := by
  decide +kernel

theorem arithmetic (s : Int) (a b c : Bool) :
    observe s a b c (s+8)=((a ^^ b) ^^ c) ∧
    run (observe s a b c) 4 (s+8)=((a && b) ^^ (c && !b)) ∧
    run (observe s a b c) 5 (s+12)=(!(a && b) ^^ (c && b)) := by
  obtain ⟨x,y,z⟩ := values a b c
  have w := cut s a b c
  constructor
  · rw [show s+8=s-8+↑(16:Nat) by omega,w _ (by decide),x]
  constructor
  · rw [show s+8=s-8+↑(4:Nat)+↑(12:Nat) by omega,rolling w 4 _ (by decide),y]
  · rw [show s+12=s-8+↑(5:Nat)+↑(15:Nat) by omega,rolling w 5 _ (by decide),z]

theorem ordinary (s : Int) (a b : Bool) :
    run (gate s a b) 8 (s+8)=(a ^^ b) ∧
    run (gate s a b) 12 (s+8)=(a && b) ∧
    run (gate s a b) 13 (s+12)=(!(a && b)) := by
  rw [show 12=8+4 by decide,show 13=8+5 by decide,run_add _ 8 4,run_add _ 8 5]
  simpa [observe] using arithmetic s a b false

end Rule30.HiddenBeacon
