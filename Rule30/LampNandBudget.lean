import Rule30.QuickLibrarySteerPicketVaultSound
import Rule30.QuickTransfer

/-!
A certificate for quiet intervals of the stationary eight-tick NAND
register. We reuse the verified local prefix-tree checker. A quiet
round begins with an odd rank at least three. At its first tick the
rank drops strictly. Through the remainder of the round it cannot rise.
-/
namespace Rule30.Quick.LampNand
open Packet Plan.Packed
open Seven.Library.Steer.Picket.Vault
open Seven.Library.Steer.Picket.Vault.Tree

set_option Elab.async false

def every (f : Nat → Bool) : Tree → Bool
  | leaf n => f n
  | node _ a b => every f a && every f b

/-- The transferred bit is the old fourth site. -/
def transferOf (b : Bool) (x : Nat) := transfer x && (x.testBit 3 == b)

/-- Upper bound on the number of consecutive rounds without this transfer. -/
def bound (b : Bool) : Nat := if b then 144 else 150

def quietRank (b : Bool) (n : Nat) := decide (3 ≤ n ∧ n ≤ 2 * bound b + 1 ∧ n % 2 = 1)

def start (b : Bool) (s : Tree) : Bool := decide (∀ z : Fin 32,
  Ready z.val → transferOf b z.val = false → every (quietRank b) (follow 5 s z.val) = true)

def later (s : Tree) := every (fun n => decide (n ≠ 1)) s

theorem read {f : Nat → Bool} {s : Tree} (h : every f s = true) (x : Row) (i : Int) :
    f (rank s x i) = true := by
  induction s generalizing i with
  | leaf n => exact h
  | node _ a b ia ib =>
    rw [every,Bool.and_eq_true] at h
    rw [rank]
    split
    · exact ib h.2 _
    exact ia h.1 _

theorem interior {s : Tree} (h : later s = true) (x : Row) :
    rank s x 1 ≠ 1 :=
  of_decide_eq_true (read (f:=fun n => decide (n ≠ 1)) h x 1)

theorem initial {b : Bool} {s : Tree} (h : start b s = true) {x : Nat} (ready : Ready x)
    (q : transferOf b x = false) :
    3 ≤ rank s (row x) 1 ∧ rank s (row x) 1 ≤ 2 * bound b + 1 ∧ rank s (row x) 1 % 2 = 1 := by
  let y := x % 2^5
  have l : y < 32 := Nat.mod_lt _ (by decide)
  have a : Agree x y 5 := Agree.truncate x 5
  have r : Ready y := by
    unfold Ready
    rw [←a 0 (by decide),←a 1 (by decide),←a 2 (by decide)]
    exact ready
  have m : transferOf b y = false := by
    unfold transferOf transfer enable augend addend
    rw [←a 0 (by decide),←a 2 (by decide),←a 3 (by decide),←a 4 (by decide)]
    exact q
  have p : Has (row x) 1 5 y := fun i hi =>
    ((right 0 x i).trans (a i hi)).symm
  have v := of_decide_eq_true h ⟨y,l⟩ r m
  rw [walk _ _ _ p]
  exact of_decide_eq_true (read v _ _)

theorem descent (x : Row) {a b : Tree} {f : Bool} (q : x 0 = f)
    (e : holds a b f = true) (p : f = true → rank a x 1 ≠ 1) :
    rank b (Rule30.step x) 1 < rank a x 1 + 1 - cost f (rank a x 1) := by
  rw [depart a x] at p ⊢
  rw [holds,Bool.and_eq_true,Bool.and_eq_true] at e
  apply falls x 1 e.1.1 _ p
  rw [show (1:Int)-1=0 by decide,q]
  cases x 1
  · exact e.1.2
  exact e.2

end Rule30.Quick.LampNand
