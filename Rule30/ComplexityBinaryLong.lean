import Rule30.ComplexityBinaryDivision

/-!
Whole-row tables, high bit first. The emitted bit is the next
binary quotient bit. Only the remainder is needed in the state.
Skip the leading 15 quotient bits when feeding the source table.
-/
namespace Rule30.Complexity.Packed.Binary
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Balanced (Op act exec)
open Balanced.Op
open Actions (Cell)
open Positive (Pin Plan load)
open Rotor.Cap (detector)
set_option maxHeartbeats 4600000
set_option maxRecDepth 9200
set_option Elab.async false
variable {α : Type} {b : Bool} {m : Nat}

namespace Patch.Serial
variable {j : Nat}

def push (r b : Nat) : Nat × Nat := ((2*r+b)/9586,(2*r+b)%9586)

theorem tiny {r b : Nat} (a : r<9586) (d : b<2) :
    (push r b).1<2 ∧ (push r b).2<9586 := by
  unfold push
  dsimp
  omega

/-- Output as a number is used for the specification. Each push
uses the new input digit and the previous remainder only. -/
def long : Nat → Nat → Nat × Nat
  | 0,j => (j/9586,j%9586)
  | k+1,j =>
    let p := long k (j/2)
    let v := push p.2 (j%2)
    (2*p.1+v.1,v.2)

theorem high (k j : Nat) :
    long k j=(j/9586,j%9586) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [long,ih]
    simp only [push, Prod.mk.injEq]
    omega

theorem starts (l : j<2^(m+15)) : long (m+15) j=long m j ∧ j/2^(m+15)=0 := by
  rw [high,high,Nat.div_eq_of_lt l]
  exact ⟨rfl,rfl⟩

def choose (low : Bool) (m j : Nat) : Nat × Nat :=
  if low then
    let p := series m 3295 (j/2)
    (p.1,residue m (j%2) (j/2/2^m) p.2)
  else
    let p := long (m+15) j
    (p.1%2^m,p.2)

theorem grows (low : Bool) (m j : Nat) : (choose low m j).1<2^m ∧ (choose low m j).2=j%9586 := by
  cases low
  · simp only [choose,Bool.false_eq_true,if_false,high]
    exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _),trivial⟩
  · exact ⟨(size m (j/2) (c:=3295) (by decide)).1,field m j⟩

theorem position (low : Bool) (a : j%9586=6591) (b : j<9586*2^m) :
    (choose low m j).1=j/9586 := by
  cases low
  · simp only [choose,Bool.false_eq_true,if_false,high]
    exact Nat.mod_eq_of_lt (by omega)
  · change (series m 3295 (j/2)).1=_
    have e := atPin (m:=m) (i:=j/9586) (by omega)
    rwa [show 6591+9586*(j/9586)=j by omega] at e

def printCell (low : Bool) (m : Nat) (f : Nat → Bool) (j : Nat) : Bool :=
  let v := choose low m j
  if j<36 then Finger.board [] (-↑v.2)
  else if 36+9586*(2^m+1)≤j then false
  else if v.2=6591 then (if j<9586*2^m then f v.1 else false)
  else Switch.load (Finger.block false) Switch.zero ((v.2+9550)%9586)

theorem emits (low : Bool) (m j : Nat) (f : Nat → Bool) :
    printCell low m f j=cell (2^m) f j := by
  simp only [printCell,cell,(grows low m j).2]
  split
  · rw [Nat.mod_eq_of_lt (a:=j) (b:=9586) (by omega)]
  split
  · rfl
  split
  · split
    · rw [position low (by assumption) (by assumption)]
    rfl
  rw [show (j%9586+9550)%9586=(j+9550)%9586 by omega]

theorem orbit (low : Bool) {f : Nat → Bool} {v : List Bool}
    (a : Prints f v) (e : v.length=2^m) :
    Rule30.run (row m (printCell low m f)) (clock (2^m)) (atSite m)=
      decide (Finger.result (v++[false]) 2=2) :=
  prediction a e (fun i _ => emits low m i f)

end Patch.Serial
end Rule30.Complexity.Packed.Binary
