import Rule30.HiddenTileLaunch

/-!
Three further period-17 segments. The two new ones use a phase
offset between their ends. The moving front will cross each segment
in a different number of ticks and remove the offset on arrival.
-/
namespace Rule30.HiddenTile.Pace
open Ruler (frame)

inductive Piece where
  | short | middle | long
  deriving DecidableEq

open Piece

def span : Piece → Nat
  | short => 54
  | middle => 78
  | long => 102

def cost : Piece → Nat
  | short => 48
  | middle => 68
  | long => 87

def phase : Piece → Nat
  | short => 3
  | middle => 0
  | long => 15

def base : Piece → Nat
  | short => 0x1c6e75af1b9d6b
  | middle => 0x1ca53f47294fd1ca53f4
  | long => 0x1c6e75af1b9e2bc543884630e2

def layer (b : Piece) : Nat → Nat
  | 0 => base b
  | t+1 => tick (2^(span b)*(clock false t%4)+layer b t)%2^(span b)

def body (b : Piece) (p : Nat) := layer b (p%17)

/-- A wider version of Stage for the new carriers. Each record
uses ten bits of tree offset, eight bits of width and 24 high bits.
The low bits are shared by a whole row. -/
structure Book where
  count : Nat
  bits : Nat
  low : Nat
  data : Nat
  tree : Nat

namespace Book

def chunk (s : Book) (i : Nat) := s.data >>> (42*i)
def pos (s : Book) (i : Nat) := s.chunk i%1024
def width (s : Book) (i : Nat) := (s.chunk i >>> 10)%256
def value (s : Book) (i : Nat) := s.low+(((s.chunk i >>> 18)%2^24) <<< s.bits)
def On (s : Book) (x : Row) (j : Int) := ∃ i<s.count, Strip x j (s.width i) (s.value i)

def leaf (s : Book) (i k p : Nat) :=
  decide (i<s.count ∧ s.width i+2≤k ∧ (tick p)%2^(s.width i)=s.value i)

/-- Each nine-bit instruction names a leaf or splits on the next
unknown bit and gives the distance to the right subtree. -/
def follows (s : Book) (tree : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, a, k, p =>
    let op := (tree >>> (9*a))%512
    if op<256 then s.leaf op k p else
      s.follows tree fuel (a+1) (k+1) (p%2^k) &&
      s.follows tree fuel (a+(op-256)) (k+1) (2^k+p%2^k)

theorem sound {s : Book} {tree fuel a k p t : Nat} {x : Row} {j : Int}
    (ok : s.follows tree fuel a k p=true) (h : Strip (frame x t) j k p) :
    s.On (frame x (t+1)) j := by
  induction fuel generalizing a k p with
  | zero => simp [follows] at ok
  | succ fuel ih =>
    rw [follows] at ok
    split at ok
    · rw [leaf,decide_eq_true_eq] at ok
      exact ⟨_,ok.1,h.next.trim (by have := ok.2.1;omega) ok.2.2⟩
    · obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
      exact h.branch.elim (ih u) (ih v)

def test (s r : Book) (p i : Nat) : Bool :=
  decide (2≤s.width i ∧ s.value i%4=clock false p%4) &&
  r.follows s.tree 10 (s.pos i) (s.width i) (s.value i)

def check (s r : Book) (p : Nat) : Bool :=
  (List.range s.count).all (s.test r p)

end Book
end Rule30.HiddenTile.Pace
