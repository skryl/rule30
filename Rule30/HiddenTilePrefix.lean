import Rule30.HiddenTile

/-!
A certificate for a moving strip. Every branch splits on one more bit
of the actual row. The branch must end with a prefix of the next row
forced by Rule 30. The higher rays have no boundary condition.
-/
namespace Rule30.HiddenTile
open Ruler (frame)

def Strip (x : Row) (j : Int) (k p : Nat) : Prop :=
  ∀ i : Nat, i<k → x (j+i)=p.testBit i

theorem Strip.trim {x : Row} {j : Int} {k p : Nat} (h : Strip x j k p)
    {m q : Nat} (u : m≤k) (e : p%2^m=q) : Strip x j m q := by
  intro i a
  rw [h i (by omega),←e,Nat.testBit_mod_two_pow]
  simp [a]

theorem Strip.branch {x : Row} {j : Int} {k p : Nat} (h : Strip x j k p) :
    Strip x j (k+1) (p%2^k) ∨ Strip x j (k+1) (2^k+p%2^k) := by
  have r := h.trim (m:=k) (q:=p%2^k) (by omega) rfl
  have z := Nat.testBit_lt_two_pow (x:=p%2^k) (i:=k) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  cases v : x (j+k) with
  | false =>
    left
    intro i a
    by_cases u : i=k
    · rw [u,v,z]
    exact r i (by omega)
  | true =>
    right
    intro i a
    by_cases u : i=k
    · rw [u,v,Nat.testBit_two_pow_add_eq,z];rfl
    have g : i<k := by omega
    rw [Nat.testBit_two_pow_add_gt g]
    exact r i g

theorem Strip.next {x : Row} {j : Int} {t k p : Nat} (h : Strip (frame x t) j k p) :
    Strip (frame x (t+1)) j (k-2) (tick p) := by
  intro i a
  rw [advance,tick_bit,h i (by omega),show j+↑i+1=j+↑(i+1) by omega,
    show j+↑i+2=j+↑(i+2) by omega,h (i+1) (by omega),h (i+2) (by omega)]

def Fresh (x : Row) (j : Int) (t : Nat) := ∀ i<j, x i=lane false t (i-j)

theorem Fresh.pair {x : Row} {j : Int} {t k p : Nat} (h : Fresh x j t)
    (a : Strip x j k p) (l : 2≤k) (g : p%4=clock false t%4) :
    ∀ i<j+2, x i=lane false t (i-j) := by
  intro i hi
  by_cases v : i<j
  · exact h i v
  have s := a.trim (m:=2) (q:=clock false t%2^2) l g
  rw [show i=j+↑(i-j).toNat by omega]
  rw [s _ (by omega),Nat.testBit_mod_two_pow,lane]
  simp only [decide_eq_true (show (i-j).toNat<2 by omega),Bool.true_and]
  congr 1
  omega

theorem Fresh.next {x : Row} {j : Int} {t k p : Nat} (h : Fresh (frame x t) j t)
    (a : Strip (frame x t) j k p) (l : 2≤k)
    (g : p%4=clock false t%4) : Fresh (frame x (t+1)) j (t+1) := by
  have u := h.pair a l g
  intro i hi
  rw [advance,lane_next,u i (by omega),u (i+1) (by omega),u (i+2) (by omega),
    show i+1-j=i-j+1 by omega,show i+2-j=i-j+2 by omega]

/-- An entry gives a width, its high bits and the address of its proof.
The common low word of all entries is stored once. -/
structure Stage where
  count : Nat
  bits : Nat
  low : Nat
  data : Nat
  proofs : Nat

namespace Stage

def chunk (s : Stage) (i : Nat) := s.data >>> (40*i)
def pos (s : Stage) (i : Nat) := s.chunk i % 512
def width (s : Stage) (i : Nat) := (s.chunk i >>> 9) % 128
def value (s : Stage) (i : Nat) := s.low + (((s.chunk i >>> 16)%2^24) <<< s.bits)

def On (s : Stage) (x : Row) (j : Int) : Prop :=
  ∃ i<s.count, Strip x j (s.width i) (s.value i)

def leaf (s : Stage) (i k p : Nat) :=
  decide (i<s.count ∧ s.width i+2≤k ∧ (tick p)%2^(s.width i)=s.value i)

/-- A byte below 200 names the target prefix. A higher byte means to
split and use two subtrees, with the right subtree at the given offset. -/
def follows (s : Stage) (tree : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, a, k, p =>
    let b := (tree >>> (8*a)) % 256
    if b < 200 then s.leaf b k p else
      s.follows tree fuel (a+1) (k+1) (p%2^k) &&
      s.follows tree fuel (a+(b-200)) (k+1) (2^k+p%2^k)

theorem sound {s : Stage} {tree fuel a k p t : Nat} {x : Row} {j : Int}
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

def test (s r : Stage) (t i : Nat) : Bool :=
  decide (2≤s.width i ∧ s.value i%4=clock false t%4) &&
  r.follows s.proofs 10 (s.pos i) (s.width i) (s.value i)

def check (s r : Stage) (t : Nat) : Bool :=
  (List.range s.count).all (s.test r t)

theorem close {s r : Stage} {t : Nat} {x : Row} {j : Int}
    (ok : s.check r t=true)
    (h : Fresh (frame x t) j t ∧ s.On (frame x t) j) :
    Fresh (frame x (t+1)) j (t+1) ∧ r.On (frame x (t+1)) j := by
  obtain ⟨fresh,i,hi,w⟩ := h
  have q := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  rw [test,Bool.and_eq_true,decide_eq_true_eq] at q
  exact ⟨fresh.next w q.1.1 q.1.2,sound q.2 w⟩

end Stage
end Rule30.HiddenTile
