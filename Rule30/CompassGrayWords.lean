import Rule30.CompassTallyFork

/-!
An unbounded pair of words. Record 2i is bit i of X and record
2i+1 is bit i of Y. Interleaving gives the reflected binary Gray
code of a rank. Both directions of this coding are effective.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Gray
open Plan.Packed (pack pack_bit)

def gray (n : Nat) := n ^^^ (n >>> 1)

theorem bit (n j : Nat) : (gray n).testBit j=(n.testBit j ^^ n.testBit (j+1)) := by
  rw [gray,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_comm]

def peel (word : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => word ^^^ (peel word k >>> 1)

def undo (word : Nat) := peel word (word.log2+1)

theorem stable (word k j : Nat) (h : word.log2+1≤k+j) :
    (peel word (k+1)).testBit j=(peel word k).testBit j := by
  induction k generalizing j with
  | zero => simp [peel,Watched.short word j (by omega)]
  | succ k ih =>
    conv => lhs;rw [peel,Nat.testBit_xor,Nat.testBit_shiftRight]
    conv => rhs;rw [peel,Nat.testBit_xor,Nat.testBit_shiftRight]
    have f := ih (1+j) (by omega)
    rw [f]

theorem restored (word : Nat) : gray (undo word)=word := by
  apply Nat.eq_of_testBit_eq
  intro j
  have h := stable word (word.log2+1) j (by omega)
  rw [peel,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_comm 1 j] at h
  rw [bit,undo,←h]
  simp

theorem unique {a b : Nat} (h : gray a=gray b) : a=b := by
  have e (k j : Nat) (hi : a.log2+b.log2+1≤k+j) : a.testBit j=b.testBit j := by
    induction k generalizing j with
    | zero => rw [Watched.short a j (by omega),Watched.short b j (by omega)]
    | succ k ih =>
      have u := congrArg (fun n : Nat => n.testBit j) h
      dsimp only at u
      rw [bit,bit,ih (j+1) (by omega)] at u
      simpa using u
  exact Nat.eq_of_testBit_eq fun j => e (a.log2+b.log2+1) j (by omega)

structure Words where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

def Words.record (u : Words) (j : Nat) :=
  if j%2=0 then u.x.testBit (j/2) else u.y.testBit (j/2)

def Words.join (u : Words) := pack u.record (2*(u.x.log2+u.y.log2+1))

def split (w : Nat) : Words :=
  ⟨pack (fun i => w.testBit (2*i)) (w.log2+1),
   pack (fun i => w.testBit (2*i+1)) (w.log2+1)⟩

theorem Words.even (u : Words) (j : Nat) : u.record (2*j)=u.x.testBit j := by
  rw [record,if_pos (by omega),show 2*j/2=j by omega]

theorem Words.odd (u : Words) (j : Nat) : u.record (2*j+1)=u.y.testBit j := by
  rw [record,if_neg (by omega),show (2*j+1)/2=j by omega]

theorem Words.exact {u v : Words} (h : ∀ j, u.record j=v.record j) : u=v := by
  have a : u.x=v.x := Nat.eq_of_testBit_eq fun j => by rw [←even,←even,h]
  have b : u.y=v.y := Nat.eq_of_testBit_eq fun j => by rw [←odd,←odd,h]
  cases u;cases v;congr

theorem Words.joined (u : Words) (j : Nat) : u.join.testBit j=u.record j := by
  rw [join,pack_bit]
  by_cases h : j<2*(u.x.log2+u.y.log2+1)
  · rw [decide_eq_true h,Bool.true_and]
  rw [decide_eq_false h,Bool.false_and,record,Watched.short u.x _ (by omega),
    Watched.short u.y _ (by omega)]
  simp

theorem separated (w j : Nat) : (split w).record j=w.testBit j := by
  simp only [split,Words.record,pack_bit]
  by_cases h : j/2<w.log2+1
  · rw [decide_eq_true h,Bool.true_and,Bool.true_and]
    split
    · rw [show 2*(j/2)=j by omega]
    rw [show 2*(j/2)+1=j by omega]
  rw [decide_eq_false h,Bool.false_and,Bool.false_and,Watched.short w j (by omega)]
  simp

def Words.rank (u : Words) := undo u.join

def state (n : Nat) := split (gray n)

theorem atRank (u : Words) : state u.rank=u := by
  apply Words.exact
  intro j
  rw [state,Words.rank,restored,separated,u.joined]

theorem rankAt (n : Nat) : (state n).rank=n := by
  apply unique
  rw [Words.rank,restored]
  exact Nat.eq_of_testBit_eq fun j => by rw [Words.joined,state,separated]

theorem record (n j : Nat) :
    (state n).record j=(n.testBit j ^^ n.testBit (j+1)) := by
  rw [state,separated,bit]

end Rule30.Rotor.Front.Pair.Compass.Gray
