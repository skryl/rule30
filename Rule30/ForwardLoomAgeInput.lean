import Rule30.ForwardLoomAgeBits

/-! Three terms for the initial rank. The only variable frame
positions are the leading D/E and the middle D. -/
namespace Rule30.ForwardLoom.Weights
open SparseTag (Bits frame)
open SparseTag.Duel (size unit cut tag copies raw expanded leftBlock rightBlock)
open Rotor.Front.Pair.Compass.Queue

def depth (N : Nat) := N/14-2
def inputBase (N : Nat) :=
  2513169434933+2^42*(series 42 2513173629220 (depth N)+2^(42*depth N)*2515316918564)
def inputShift (m : Nat) := 2^42*(2^(42*(m+1))*4194288)
def inputBit (b : Bool) := if b then 2147483632 else 0

theorem blocks (m n : Nat) : depth (size m n)=m+1+1+n := by
  dsimp [size,depth]
  omega

theorem baseline (N : Nat) :
    inputBase N=launch 0 (cut++(copies unit (depth N)++frame none)) := by
  rw [formula,append cut,append (copies unit _),packed _ (by decide),sizeCopies,←Nat.mul_assoc]
  change inputBase N=1*(2513169434932+2^42*
    (series 42 2513173629220 (depth N)+2^(42*depth N)*2515316918564)+1)
  rw [inputBase]
  omega

theorem below (N : Nat) (h : 28≤N) : inputBase N≤2^(3*N) := by
  rw [baseline]
  apply Nat.le_trans (Rotor.Front.Pair.Compass.Queue.range ..).2
  apply Nat.pow_le_pow_right (by decide)
  rw [limit,List.length_append,List.length_append,sizeCopies]
  change 0+3*(14+(14*depth N+14))≤_
  dsimp [depth]
  omega

private theorem arrange (w z y : Nat) :
    2^0*(2513169434932+w+2^(3*14)*z+1)+2^42*y=2513169434933+2^42*(z+y)+w := by omega

private theorem offset {u v x : Bits} {m n r p c a : Nat}
    (l : 0<u.length) (len : v.length=u.length)
    (gap : body v+r=body u+0) (L : 3*u.length=p)
    (C : body u=c) (A : body x=a) :
    body (band u v x m n)+2^(p*m)*r=series p c (m+1+n)+2^(p*(m+1+n))*a := by
  have g := measured x m n r 0 l len gap
  rw [L,C,A,Nat.mul_zero,Nat.add_zero] at g
  exact g

private theorem changed (m n : Nat) :
    body (band unit cut (frame none) (m+1) n)+2^(42*(m+1))*4194288=
    series 42 2513173629220 (m+1+1+n)+2^(42*(m+1+1+n))*2515316918564 := by
  exact offset (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem flag (b : Bool) :
    body (frame (tag b))=2513169434932+inputBit b := by cases b <;> decide

theorem initial (m n : Nat) (b : Bool) :
    launch 0 (raw m n b)+inputShift m=inputBase (size m n)+inputBit b := by
  have g : raw m n b=frame (tag b)++band unit cut (frame none) (m+1) n := by
    rw [expanded,leftBlock,rightBlock,List.append_assoc,List.append_assoc];rfl
  have l : (frame (tag b)).length=14 := by cases b <;> decide
  rw [g,formula,append (frame (tag b)),flag,l,inputBase,blocks,←changed,inputShift]
  exact arrange (inputBit b) (body (band unit cut (frame none) (m+1) n)) (2^(42*(m+1))*4194288)

end Rule30.ForwardLoom.Weights
