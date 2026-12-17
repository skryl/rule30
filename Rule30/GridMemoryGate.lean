import Rule30.GridMemoryRead

/-!
Apply the one-cell test to a physical control on the same run.
The operation's dependence on its predecessor distinguishes all
the old data words at a single shared turn.
-/
namespace Rule30.Grid.Interleaved
open Wire (Digits)
open Wire.Peres (Data)
open Wire.Stream (install beginTime)
open Wire.Head (differs)
open Product (instruction state rowAt change)
open Product.Memory (branch visible second)

def use (m : Nat) (p : Data) (j : Nat) (x y : Digits) :=
  (instruction m p (mix x y) j).keep

theorem actual (m : Nat) (p : Data) (j : Nat) (x y : Digits) :
    let w := mix x y
    let a := state m p w j
    let b := state m p w (j+1)
    b=((instruction m p w j).data ^^ (use m p j x y && a)) ∧
      run (change (rowAt m p w j)) 3 1=(b ^^ use m p j x y) :=
  ⟨Product.performs _ _ _ _,Product.feedback _ _ _ _⟩

theorem branch_at {m n t j : Nat} (p : Data) (x y : Digits)
    (date : t=beginTime m+2*n+1+3) (turn : 3*j=2*n+3) :
    branch (rowAt m p (mix x y) j)= !raw m p 3 t x y := by
  rw [visible,rowAt,Product.view,raw,show t=beginTime m+3*j+1 by omega,run]
  rfl

theorem probe {m n t j : Nat} (p : Data) (x y : Digits)
    (date : t=beginTime m+2*n+1+3) (turn : 3*j=2*n+3) :
    (use m p j x y ^^ use m p j x (Transit.Integrals.flip y (n+2)))= !raw m p 3 t x y := by
  have f := (second m p (mix x y) (3*j)).2.2
  have g : Wire.Head.flip (mix x y) (3*j+1)=mix x (Transit.Integrals.flip y (n+2)) := by
    rw [show 3*j+1=2*(n+2) by omega,←toggle]
    funext i
    unfold Wire.Head.flip Transit.Integrals.flip
    split
    · next e => rw [e]
    rfl
  rw [g] at f
  exact f.trans (branch_at p x y date turn)

theorem gate {m n t h i j : Nat} {x z : Digits} (p : Data) (y : Digits)
    (l : i≤n) (d : differs x z i) (date : t=beginTime m+2*n+1+3)
    (turn : 3*j=2*n+3) (e : t+1=2^h) :
    ∃ v, Allowed y v i (n+2) ∧ v (n+1)=y (n+1) ∧ use m p j x v≠use m p j z v := by
  obtain ⟨v,a,b⟩ := one_cell p y l d date e
  have f : v (n+1)=y (n+1) := a _ (by omega)
  by_cases r : use m p j x v=use m p j z v
  · refine ⟨Transit.Integrals.flip v (n+2),?_,?_,?_⟩
    · intro k g
      rw [Transit.Integrals.flip,if_neg (by omega),a _ (by omega)]
    · rw [Transit.Integrals.flip,if_neg (by omega),f]
    intro c
    have ix := probe p x v date turn
    have iz := probe p z v date turn
    rw [r,c,iz] at ix
    exact b ((show ∀ a b : Bool,(!b)=(!a) → a=b by decide) _ _ ix)
  exact ⟨v,fun k g => a _ (by omega),f,r⟩

theorem decision {m n t h j : Nat} {x z : Digits} {p : Data}
    (date : t=beginTime m+2*n+1+3) (turn : 3*j=2*n+3) (e : t+1=2^h)
    (same : ∀ v,use m p j x v=use m p j z v) : Product.Same x z (n+1) := by
  apply Classical.byContradiction
  intro a
  obtain ⟨i,l,d⟩ := earliest a
  obtain ⟨v,_,_,ne⟩ := gate p (fun _ => false) (by omega : i≤n) d date turn e
  exact ne (same v)

end Rule30.Grid.Interleaved
