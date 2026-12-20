import Rule30.GridRevisitMajorityReward

/-!
A common instruction format. One unsigned pin controls a 246-ray operation every 168 ticks. High digits remain in the pulse train and low digits steer later rewards.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

structure Op where
  law : Bool → Nat → Prop
  next : Bool → Nat → Nat
  stock : Bool → Tape → Tape
  pin : Nat
  fits : pin<246
  clear : ∀ a s, stock a s 0=false
  fixed : ∀ a, Prefix (stock a) 246
  literal : ∀ {w n}, Prefix w n → 2≤n → ∀ a alt s,
    steps (w (stock a s)) 8=RingScan.replace (steps (w (stock alt s)) 8) (n+pin) a
  move : ∀ {x s : Tape} {n c k : Nat} {a : Bool}, 2≤n → Holds x n (2*c+k) →
    drop x n=stock a s → law a k →
    Holds x (n+246) (2*(c+14)+next a k) ∧ drop x (n+246)=s

def arithmetic (neg : Bool) : Op where
  law := legal neg
  next := unit neg
  stock := load neg
  pin := offset neg
  fits := by cases neg <;> decide
  clear := by intro a s; cases neg <;> rfl
  fixed := layout neg
  literal := fun p e => switch p e neg
  move := by
    intro x s n c k a hn h d l
    obtain ⟨r,p⟩ := pass hn h d
    have z := held r
    have f : legal neg a (2*c+k) := fun e => Nat.le_trans (l e) (by omega)
    rw [result _ _ _ f] at z
    rw [show 2*(c+14)+unit neg a k=28+unit neg a (2*c+k) by
      cases neg <;> simp [unit,legal] at * <;> omega]
    exact ⟨z,p⟩

def reward (want : Bool) : Op where
  law := fun _ _ => True
  next := Reward.next want
  stock := Reward.load want
  pin := Reward.offset want
  fits := by cases want <;> decide
  clear := by intro a s; cases want <;> rfl
  fixed := Reward.layout want
  literal := fun p e => Reward.switch p e want
  move := by
    intro x s n c k a hn h d _
    rw [show 2*(c+14)+Reward.next want a k=28+Reward.next want a (2*c+k) by
      unfold Reward.next bit
      rw [show (2*c+k)%2=k%2 by omega]
      omega]
    exact Reward.update hn h d

def add := arithmetic false
def subtract := arithmetic true
def even := reward false
def odd := reward true

theorem operations (a : Bool) (k : Nat) :
    add.next a k=k+a.toNat ∧ subtract.next a k=k-a.toNat ∧
    (subtract.law a k ↔ a.toNat≤k) ∧
    even.next a k=k+2*((!bit k) && !a).toNat ∧
    odd.next a k=k+2*(bit k && !a).toNat := by
  simp [add,subtract,arithmetic,unit,legal,even,odd,reward,Reward.next,Reward.bonus]

abbrev Input := Nat → Bool
def tailIn (a : Input) : Input := fun r=>a (r+1)

def stock : List Op → Input → Tape → Tape
  | [],_,s => s
  | o::p,a,s => o.stock (a 0) (stock p (tailIn a) s)

def value : List Op → Input → Nat → Nat
  | [],_,k => k
  | o::p,a,k => value p (tailIn a) (o.next (a 0) k)

def Safe : List Op → Input → Nat → Prop
  | [],_,_ => True
  | o::p,a,k => o.law (a 0) k ∧ Safe p (tailIn a) (o.next (a 0) k)

variable {p q : List Op} {u : Input} {c : Nat}

theorem safe_of_append (l : Safe (p++q) u k) : Safe p u k := by
  induction p generalizing u k with
  | nil => trivial
  | cons o p ih => exact ⟨l.1,ih l.2⟩

theorem execute (hn : 2≤n) (h : Holds x n (2*c+k)) (l : Safe p u k)
    (d : drop x n=stock p u s) :
    Holds x (n+246*p.length) (2*(c+14*p.length)+value p u k) ∧
    drop x (n+246*p.length)=s := by
  induction p generalizing n c k u with
  | nil => exact ⟨h,d⟩
  | cons o p ih =>
    obtain ⟨v,r⟩ := o.move hn h d l.1
    rw [List.length_cons,show n+246*(p.length+1)=n+246+246*p.length by omega,
        show c+14*(p.length+1)=c+14+14*p.length by omega]
    exact ih (by omega) v l.2 r

end Signed

end Rule30.Grid.Revisit.Majority
