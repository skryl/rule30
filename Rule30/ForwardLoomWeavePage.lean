import Rule30.ForwardLoomWeave

/-!
Check transitions of variable-length prefixes. The low word is common
to all prefixes in the page. A record consists of its tree offset,
width, and remaining high bits. A leaf names a successor prefix.
Internal nodes branch on the next actual ray.
-/
namespace Rule30.ForwardLoom.Weave
open HiddenTile
open Ruler (frame)

structure Page where
  count : Nat
  bits : Nat
  low : Nat
  data : Nat
  tree : Nat

namespace Page

def row (s : Page) (i : Nat) := s.data >>> (53*i)
def pos (s : Page) (i : Nat) := s.row i%64
def width (s : Page) (i : Nat) := (s.row i >>> 6)%2048
def value (s : Page) (i : Nat) := s.low+(((s.row i >>> 17)%2^36) <<< s.bits)
def On (s : Page) (x : Row) (j : Int) := ∃ i<s.count, Strip x j (s.width i) (s.value i)

def leaf (s : Page) (i k p : Nat) :=
  decide (i<s.count ∧ s.width i+2≤k ∧ (tick p)%2^(s.width i)=s.value i)

def follows (s : Page) (tree : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, a, k, p =>
    let op := (tree >>> (7*a))%128
    if op<32 then s.leaf op k p else
      s.follows tree fuel (a+1) (k+1) (p%2^k) &&
      s.follows tree fuel (a+(op-32)) (k+1) (2^k+p%2^k)

theorem sound {s : Page} {tree fuel a k p t : Nat} {x : Row} {j : Int}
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

def test (s r : Page) (p i : Nat) : Bool :=
  decide (2≤s.width i ∧ s.value i%4=pair p) &&
  r.follows s.tree 8 (s.pos i) (s.width i) (s.value i)

def check (s r : Page) (p : Nat) : Bool :=
  (List.range s.count).all (s.test r p)

theorem step {s r : Page} {t p : Nat} {x : Row} {j : Int}
    (ok : s.check r p=true) (h : s.On (frame x t) j) :
    Strip (frame x t) j 2 (pair p) ∧ r.On (frame x (t+1)) j := by
  obtain ⟨i,hi,w⟩ := h
  have z := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  rw [test,Bool.and_eq_true,decide_eq_true_eq] at z
  exact ⟨w.trim z.1.1 z.1.2,sound z.2 w⟩

end Page
end Rule30.ForwardLoom.Weave
