import Rule30.GridProductRank

/-!
Split a parity experiment where the observer has already read
positions 0 through k. It can retain any function of that prefix.
All later positions are given separately.
-/
namespace Rule30.Grid.Product.Memory
open Wire (Digits)
open Transit.Integrals (cube flip cube_xor)

/-- Read x through k inclusive, then use the same addresses in y. -/
def join (k : Nat) (x y : Digits) : Digits := fun i => if i≤k then x i else y i

theorem same (k : Nat) (x : Digits) : join k x x=x := by
  funext i
  simp [join]

theorem split (u i s : Nat) (f : Digits → Bool) (x : Digits) :
    cube u (i+s) f x=cube u i (fun y => cube (u+2*i) s f y) x := by
  induction s generalizing f with
  | zero => rfl
  | succ s ih =>
    rw [← Nat.add_assoc,cube,ih,show u+2*(i+s)+1=u+2*i+2*s+1 by omega]
    rfl

theorem beforeCut (u i k : Nat) (f : Digits → Bool) (x y : Digits) (h : u+2*i≤k) :
    cube u i (fun z => f (join k z y)) x=cube u i f (join k x y) := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih =>
    have l (z : Digits) :
        join k (flip z (u+2*i+1)) y=flip (join k z y) (u+2*i+1) := by
      funext j
      by_cases e : j=u+2*i+1
      · simp [join,Transit.Integrals.flip,e,show u+2*i+1≤k by omega]
      simp [join,Transit.Integrals.flip,e]
    rw [cube,cube,←ih _ (by omega)]
    simp only [l]

theorem suffix (k s : Nat) (f : Digits → Bool) (x y : Digits) :
    cube k s (fun z => f (join k x z)) y=cube k s f (join k x y) := by
  induction s generalizing f with
  | zero => rfl
  | succ s ih =>
    have l (z : Digits) :
        join k x (flip z (k+2*s+1))=flip (join k x z) (k+2*s+1) := by
      funext j
      by_cases e : j=k+2*s+1
      · simp [join,Transit.Integrals.flip,e,show ¬k+2*s+1≤k by omega]
      simp [join,Transit.Integrals.flip,e]
    rw [cube,cube,←ih]
    simp only [l]

theorem separate (u i s k : Nat) (f : Digits → Bool) (x : Digits) (e : k=u+2*i) :
    cube u i (fun y => cube k s (fun z => f (join k y z)) x) x=
      cube u (i+s) f x := by
  subst k
  simp only [suffix,split u i s f x]
  exact (beforeCut _ _ _ (fun y => cube (u+2*i) s f y) x x (by omega)).trans
    (by rw [same])

theorem joinedLetters (k d : Nat) (x y : Digits) (a b : Bool) (h : d+1≤k) :
    join k (letters x d a b) y=letters (join k x y) d a b := by
  funext i
  by_cases g : i≤k
  · simp [join,letters,g]
  simp [join,letters,g,show i≠d by omega,show i≠d+1 by omega]

end Rule30.Grid.Product.Memory
