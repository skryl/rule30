import Rule30.DoubleRelayBobbinTrackPostFlashData

/-! Bit-parallel evolution on the full eastern half-line after a
moving cut. The ordinary movie and the diagnostics use the identical
initial row. Each intervention affects at most one cell, at a generated
child rather than at an input site. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Data
open Rotor.Front.Pair.Compass.Queue
open Flare
open Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 2048

def change (x : Row) (p : Int) (e : Bool) : Row :=
  fun j => if p=j then xor (x j) e else x j

theorem original (x : Row) (p : Int) : change x p false=x := by
  funext j
  simp [change]

theorem edited (x : Row) (p : Int) : change x p true=Flare.Copy.flip x p := by
  funext j
  simp [change,Flare.Copy.flip,eq_comm]

namespace View
variable {x : Row} {i : Int} {y : Nat}

theorem forward (h : Top x i y) (t : Nat) :
    Top (run x t) (i+↑t) (Ray.walk y t) := by
  intro j
  have q := h.run t j
  rw [Ruler.frame,show i+↑j+↑t=i+↑t+↑j by omega] at q
  exact q

def edit (z j : Nat) (e : Bool) := if e then z ^^^ 2^j else z

theorem applyEdit (h : Top x i y) (j : Nat) (e : Bool) :
    Top (change x (i+j) e) i (edit y j e) := by
  intro k
  cases e with
  | false => rw [original]; exact h k
  | true =>
    rw [change,h k,edit,if_pos rfl,Nat.testBit_xor,Nat.testBit_two_pow]
    split
    · rename_i p
      rw [decide_eq_true (by omega)]
    rw [decide_eq_false (by omega),Bool.xor_false]

open Center.Reverse (word)
open Center.Masks (repeatBlock repeat_bit)

def width (n : Nat) := 143*2^n
def west (n : Nat) := repeatBlock 143 (word (fun j => Flare.bit (47+j)) 0 143) n
def pack (n z : Nat) := west n ||| (z <<< width n)

/-- Include as many periods of the initial western background as needed. -/
theorem packed (n z : Nat) :
    Top (Rounds.install 0 z) (9-↑(width n)) (pack n z) := by
  intro k
  have m : (width n:Int)%143=0 := by
    simp [width]
  have q : k%143<143 := by omega
  rw [Rounds.install,show Flare.site 0=9 by decide,pack,Nat.testBit_or,Nat.testBit_shiftLeft,
      west,repeat_bit,Center.word_bit _ _ q]
  change _=(decide (k<width n) && Flare.bit (47+(0+↑(k%143))) ||
    decide (k≥width n) && z.testBit (k-width n))
  split
  · rw [decide_eq_true (show k<width n by omega),decide_eq_false (show ¬k≥width n by omega),
      Bool.true_and,Bool.false_and,Bool.or_false]
    exact Flare.same (by omega)
  rw [decide_eq_false (show ¬k<width n by omega),decide_eq_true (show k≥width n by omega),
      Bool.false_and,Bool.true_and,Bool.false_or]
  congr 1
  omega

end View

variable (a b e f : Bool)

def siteA : Int := ↑(posA a b)+↑(tickA a b)
def siteB : Int := ↑(posB a b)+↑(tickB a b)
def beforeA := run (board a b) (tickA a b)
def afterA := change (beforeA a b) (siteA a b) e
def beforeB := run (afterA a b e) (tickB a b-tickA a b)
def afterB := change (beforeB a b e) (siteB a b) f

/-- Absolute time. Changes (if selected) are visible starting at
the corresponding tick. -/
def trial (t : Nat) :=
  if t<tickA a b then run (board a b) t
  else if t<tickB a b then run (afterA a b e) (t-tickA a b)
  else run (afterB a b e f) (t-tickB a b)

theorem ordinary (t : Nat) : trial a b false false t=run (board a b) t := by
  have g := geometry a b
  rw [trial]
  split
  · rfl
  split
  · rw [afterA,original,beforeA,←run_add,Nat.add_sub_of_le (by omega)]
  rw [afterB,original,beforeB,afterA,original,beforeA,←run_add,
    ←run_add,←Nat.add_assoc,Nat.add_sub_of_le (by omega),Nat.add_sub_of_le (by omega)]

theorem aligned :
    siteA a b=(clock a b).tap 5+↑(tickA a b) ∧
    siteB a b=(clock a b).tap 6+↑(tickB a b) := by
  rw [tap5,tap6]
  exact ⟨rfl,rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Data
