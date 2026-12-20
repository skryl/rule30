import Rule30.HiddenTileRelay

/-!
A pair of disjoint inputs on the period-17 field. Two bits carry
the datum and fourteen separate bits select this slot. The checked
cylinders use a common low prefix and relative widths, allowing a
234-cell passage while retaining short per-branch records.
-/
namespace Rule30.HiddenFollow.Pair
open HiddenTile
open Ruler (frame)

def base : Nat := 0x1ca53f47294fd2ca53f4b294fd2ca53f47294fd2ca53f4b294fd1ca53f4
def dataMask := 3*2^180
def queryMask := (0x2ca53f4 ^^^ 0x2cab4d4 : Nat)*(2^130+2^156)
def pattern (a b : Bool) := (base ^^^ (if a then dataMask else 0)) ^^^ (if b then queryMask else 0)

theorem disjoint : dataMask &&& queryMask=0 := by decide +kernel
theorem bound : ∀ a b,pattern a b<2^234 := by decide +kernel

structure Band where
  count : Nat
  bits : Nat
  low : Nat
  data : Nat
  proofs : Nat

namespace Band

def chunk (s : Band) (i : Nat) := s.data >>> (40*i)
def pos (s : Band) (i : Nat) := s.chunk i % 512
def width (s : Band) (i : Nat) := s.bits+((s.chunk i >>> 9)%32)
def value (s : Band) (i : Nat) := s.low+(((s.chunk i >>> 14)%2^26) <<< s.bits)
def On (s : Band) (x : Row) (j : Int) :=
  ∃i<s.count,Strip x j (s.width i) (s.value i)

def leaf (s : Band) (i k p : Nat) :=
  decide (i<s.count ∧ s.width i+2≤k ∧ (tick p)%2^(s.width i)=s.value i)

def follow (s : Band) (tree : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, a, k, p =>
    let b := (tree >>> (8*a))%256
    if b<200 then s.leaf b k p else
      s.follow tree fuel (a+1) (k+1) (p%2^k) &&
      s.follow tree fuel (a+(b-200)) (k+1) (2^k+p%2^k)

theorem sound {s : Band} {tree fuel a k p t : Nat} {x : Row} {j : Int}
    (ok : s.follow tree fuel a k p=true) (h : Strip (frame x t) j k p) :
    s.On (frame x (t+1)) j := by
  induction fuel generalizing a k p with
  | zero => simp [follow] at ok
  | succ fuel ih =>
    rw [follow] at ok
    split at ok
    · rw [leaf,decide_eq_true_eq] at ok
      exact ⟨_,ok.1,h.next.trim (by have := ok.2.1;omega) ok.2.2⟩
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    exact h.branch.elim (ih u) (ih v)

def test (s r : Band) (t i : Nat) : Bool :=
  decide (2≤s.width i ∧ s.value i%4=clock false t%4) &&
  r.follow s.proofs 24 (s.pos i) (s.width i) (s.value i)

def check (s r : Band) (t : Nat) := (List.range s.count).all (s.test r t)

end Band

def Good (b : Bool) (T : Nat → Band) :=
  (∀ i : Fin Relay.seam.count,
      i.val<(T 0).count ∧ (T 0).width i.val=234+Relay.seam.width i.val ∧
      (T 0).value i.val=2^234*Relay.seam.value i.val+pattern false b) ∧
  (∀t : Fin 204,(T t.val).check (T (t.val+1)) t.val=true) ∧
  (∀ i : Fin (T 204).count,i.val<Relay.seam.count ∧
      (T 204).width i.val=Relay.seam.width i.val ∧
      (T 204).value i.val=Relay.seam.value i.val)

end Rule30.HiddenFollow.Pair
