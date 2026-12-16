import Rule30.QueueDialSquareBoard

/-! Two masks, each on eleven sites. Their first occurrences are
the final generated head and the actual empty command. Neither
occurs on a productive orbit or after the single-cell veto. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Square
open Ruler (frame)
open Plan.Packed (ones ones_bit)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop_bit)

def pins (done : Bool) : List Nat := if done then
  [3,7,10,11,13,15,17,18,20,22,24] else [7,8,9,10,11,12,14,15,17,24,25]
def word (done : Bool) : Nat := if done then 0x830600 else 0x10027c0
def mark (done : Bool) (x : Row) := (pins done).all fun i => x (↑i)==(word done).testBit (i-1)
def when (done x : Bool) := if done then emptyTime x else readTime x
def span := 2^14
def grid (z : Nat) := Fast.Film.grid z 31 14
def col (z i : Nat) := (grid z).col (33-i)
def colAt (z w i : Nat) := if w.testBit (i-1) then col z i else ones span ^^^ col z i
def hits (z w : Nat) : List Nat → Nat
  | [] => ones span
  | i::xs => colAt z w i &&& hits z w xs

def ready (z : Nat) := decide (z<2^31) && (grid z).table 31
def masks (z : Nat) (done : Bool) := hits z (word done) (pins done)
def edited (x : Bool) : Nat := if x then 0x4b8637e4 else 0x476fa7c9

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem checked (x y done : Bool) :
    let z := code x y
    let m := masks z done
    let t := when done x
    ready z=true ∧ (if x=y then m=0 else m.testBit t=true ∧ m &&& ones t=0) := by
  cases x <;> cases y <;> cases done <;> decide +kernel

theorem cut (x done : Bool) :
    ready (edited x)=true ∧ masks (edited x) done=0 := by
  cases x <;> cases done <;> decide +kernel

variable {z : Nat} {x : Row}

private theorem high (l : z<2^31) (t i : Nat) (h : 31≤i) :
    (Ray.walk z t).testBit i=false := by
  induction t generalizing i with
  | zero => exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) h))
  | succ t ih =>
    rw [Ray.walk,Ray.hop_bit,ih i h,ih _ (by omega),ih _ (by omega)]
    rfl

private theorem fits (z : Nat) (h : ready z=true) :
    (grid z).Fits (fun i => z.testBit i.toNat) 31 := by
  rw [ready,Bool.and_eq_true,decide_eq_true_eq] at h
  let v : Row := fun i => z.testBit i.toNat
  have a : Fast.Top v 0 z := by intro i;simp [v]
  constructor
  · intro i l u
    have b : (grid z).col i=0 := by
      rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> rfl
    rw [b,Nat.zero_testBit,show (grid z).top=32 from rfl,
      show (↑(32:Nat):Int)-↑i=0+↑(32-i:Nat) by omega,a.run]
    exact high h.1 _ _ (by omega)
  · intro i l
    change z.testBit (↑(32:Nat)-↑(i+2:Nat):Int).toNat=z.testBit (31-1-i)
    congr 1
    omega
  exact h.2

private theorem observed (q : Fast.Top x 1 z) (h : ready z=true) (t i : Nat)
    (l : 1≤i ∧ i≤31) : frame x t (↑i)=(col z i).testBit (t%span) := by
  let v : Row := fun i => z.testBit i.toNat
  have a : Fast.Top v 0 z := by intro i;simp [v]
  have g := (fits z h).read t (33-i) (by omega)
  rw [show (grid z).top=32 from rfl,
    show (↑(32:Nat):Int)-↑(33-i:Nat)=0+↑(i-1:Nat) by omega,a.run] at g
  rw [show (↑i:Int)=1+↑(i-1:Nat) by omega,q.run]
  exact g

private theorem window (q : Fast.Top x 1 z) (h : ready z=true) (w t : Nat) (xs : List Nat)
    (u : ∀i∈xs,1≤i ∧ i≤31) :
    (hits z w xs).testBit (t%span)=true ↔
    ∀i∈xs,frame x t (↑i)=w.testBit (i-1) := by
  induction xs with
  | nil =>
    rw [hits,ones_bit,decide_eq_true (Nat.mod_lt _ (by decide : 0<span))]
    simp
  | cons i xs ih =>
    rw [hits,Nat.testBit_and,Bool.and_eq_true,ih (fun j l => u j (by simp [l]))]
    simp only [List.forall_mem_cons]
    rw [observed q h _ _ (u i (by simp)),colAt]
    cases w.testBit (i-1)
    · simp [Nat.testBit_xor,ones_bit,Nat.mod_lt _ (by decide : 0<span)]
    simp

theorem maskAt (q : Fast.Top x 1 z) (h : ready z=true) (done : Bool) (t : Nat) :
    mark done (frame x t)=true ↔ (masks z done).testBit (t%span)=true := by
  have u : ∀i∈pins done,1≤i ∧ i≤31 := by cases done <;> decide
  rw [masks,window q h _ _ _ u]
  simp [mark]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Square
