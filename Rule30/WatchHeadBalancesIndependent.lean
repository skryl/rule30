import Rule30.WatchHeadBalancesStart

/-!
Independent changes at any boundary. Extending the first amount
uses at most two sites. Extending the second writes in a blank interval
strictly beyond every occupied site. Neither change is required on
the ordinary orbit. At even boundaries the address alone can also
be replaced with both amounts intact.
-/
namespace Rule30.HeadBalances
open PhaseReader (atSite)

private theorem small (v : Bits) : v.word < 2^23 := by
  rcases v with ⟨q,a,b,u,w⟩
  decide +revert +kernel

private theorem bit (v : Bits) (i : Nat) (r : Bool) :
    ({v with a:=r} : Bits).word.testBit i = (if i=3 then r else v.word.testBit i) ∧
    ({v with q:=r} : Bits).word.testBit i = (if i=4 then r else v.word.testBit i) := by
  by_cases h : i<23
  · have a : ∀ v : Bits, ∀ j : Fin 23, ∀ t : Bool,
        ({v with a:=t} : Bits).word.testBit j.val =
          (if j.val=3 then t else v.word.testBit j.val) ∧
        ({v with q:=t} : Bits).word.testBit j.val =
          (if j.val=4 then t else v.word.testBit j.val) := by
      rintro ⟨q,a,b,u,w⟩
      revert q a b u w
      decide +kernel
    exact a v ⟨i,h⟩ r
  have a (x : Bits) : x.word.testBit i=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small x)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [a,show i≠3 by omega,show i≠4 by omega]

def Counts.addA (s : Counts) (n : Nat) := {s with a:=s.a+n}
def Counts.addB (s : Counts) (n : Nat) := {s with b:=s.b+n}

theorem addA_pos (s : Counts) (n : Nat) :
    (s.addA n).left=s.left-1024*n ∧ (s.addA n).right=s.right := by
  simp only [Counts.left,Counts.right,Counts.addA,measure,Int.natCast_add,Int.mul_add,and_true,true_and]
  omega

theorem addB_pos (s : Counts) (n : Nat) :
    (s.addB n).left=s.left ∧ (s.addB n).right=s.right+1024*n := by
  simp only [Counts.left,Counts.right,Counts.addB,measure,Int.natCast_add,Int.mul_add,and_true,true_and]
  omega

def extendA (x : Row) (s : Counts) (n : Nat) :=
  HeadSplit.put (HeadSplit.put x (s.left-1024*n) true)
    (s.right-14) (HeadSplit.odd (s.a+n))

def extendB (x : Row) (s : Counts) (n : Nat) : Row := fun i =>
  if i<s.right+1024*n-17 then x i
  else (s.addB n).bits.word.testBit (i-(s.right+1024*n)+17).toNat

variable {s : Counts} {x : Row}

theorem Holds.addA (h : Holds x s) (n : Nat) :
    Holds (extendA x s n) (s.addA n) := by
  have d := s.bounds
  rw [Holds,(addA_pos _ _).1,(addA_pos _ _).2]
  constructor
  · constructor
    · rw [extendA,HeadSplit.put,if_neg (by omega),HeadSplit.put,if_pos rfl]
    intro i hi
    rw [extendA,HeadSplit.put,if_neg (by omega),HeadSplit.put,if_neg (by omega)]
    exact (Form.left h).2 i (by omega)
  intro i
  change (({s.bits with a:=HeadSplit.odd (s.a+n)} : Bits).word.testBit i) = _
  rw [(bit _ _ _).1,atSite,extendA,HeadSplit.put,HeadSplit.put,if_neg (by omega :
    s.right+(-17+(i:Int))≠s.left-1024*n)]
  simp only [show s.right+(-17+(i:Int))=s.right-14 ↔ i=3 by omega]
  split
  · rfl
  exact (Form.port h) i

theorem Holds.addB (h : Holds x s) (n : Nat) :
    Holds (extendB x s n) (s.addB n) := by
  have d := s.bounds
  rw [Holds,(addB_pos _ _).1,(addB_pos _ _).2]
  constructor
  · constructor
    · rw [extendB,if_pos (by omega)]
      exact (Form.left h).1
    intro i hi
    rw [extendB,if_pos (by omega)]
    exact (Form.left h).2 _ hi
  intro i
  rw [atSite,extendB,if_neg (by omega),
    show (s.right+1024*↑n+(-17+↑i)-(s.right+1024*↑n)+17).toNat=i by omega]

theorem untouched (h : Holds x s) {n : Nat} (p : 0<n) (i : Int) :
    extendB x s n i≠x i →
      s.right+1024*n-17≤i ∧ i≤s.right+1024*n+5 ∧ x i=false := by
  intro a
  have b : s.right+1024*n-17≤i := by
    by_cases k : i<s.right+1024*n-17
    · exact False.elim (a (by rw [extendB,if_pos k]))
    omega
  have c := (Form.right h).2 i (by omega)
  have d := (Form.right (Holds.addB h n)).2
  rw [(addB_pos _ _).2] at d
  refine ⟨b,?_,c⟩
  by_cases g : s.right+1024*n+5<i
  · exact False.elim (a ((d i g).trans c.symm))
  omega

theorem Holds.address (h : Holds x s) (a : s.half=false) (q : Bool) :
    Holds (HeadSplit.put x (s.right-13) q) {s with q:=q} := by
  have d := s.bounds
  have l : Counts.left {s with q:=q}=s.left := by simp [Counts.left,measure,a]
  have r : Counts.right {s with q:=q}=s.right := by simp [Counts.right,measure,a]
  rw [Holds,l,r]
  constructor
  · constructor
    · rw [HeadSplit.put,if_neg (by omega)]
      exact (Form.left h).1
    intro i hi
    rw [HeadSplit.put,if_neg (by omega)]
    exact (Form.left h).2 _ hi
  intro i
  change (({s.bits with q:=q} : Bits).word.testBit i) = _
  rw [(bit _ _ _).2,atSite,HeadSplit.put]
  simp only [show s.right+(-17+(i:Int))=s.right-13 ↔ i=4 by omega]
  split
  · rfl
  exact (Form.port h) i

end Rule30.HeadBalances
