import Rule30.CompassRadixCadence

/-!
Infinitely often each digit runs from its highest active record
down to its lowest, separated by the same exact number of physical
commands per record. Every finite program has unbounded such runs.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix

def size (w : Nat) (p : Program) (i : Nat) := top (w+i) (p.drop i)

def chain (w : Nat) (p : Program) (i c : Nat) :=
  let m := size w p i
  let period := modulus w p i
  ∀ j<m,
    pointer w p (c+period*j)=start w i+(m-j-1) ∧
      ∀ s, 0<s → s<period → pointer w p (c+period*j+s)<start w i

def link (w : Nat) (p : Program) (c b k : Nat) :=
  pointer w p c=k+1 ∧ pointer w p (c+1+b)=k ∧
    ∀ j<b, pointer w p (c+1+j)<k

theorem alternates (w : Nat) (p : Program) (b : Nat) :
    ∃ x, b<x ∧ sign w (top w p) (rank (w+1) p.tail x)=true := by
  cases e : sign w (top w p) (rank (w+1) p.tail (b+1))
  · have u := reversed (opposite (step (Nat.succ_pos w) p.tail (b+1))) w (top w p)
    exact ⟨b+1+1,by omega,by rw [u,e];rfl⟩
  exact ⟨_,Nat.lt_succ_self _,e⟩

theorem chains {w : Nat} (a : 0<w) (p : Program) (i limit : Nat) :
    ∃ c, limit<c ∧ chain w p i c := by
  obtain ⟨x,u,e⟩ := alternates (w+i) (p.drop i) limit
  let m := size w p i
  let r := (m+1)*x
  have g : limit<atCarry w p i r := by
    have h : x≤r := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have v := Nat.le_mul_of_pos_left r (positive w p i)
    rw [atCarry];omega
  refine ⟨_,g,?_⟩
  intro j b
  have f : atCarry w p i r+modulus w p i*j=atCarry w p i (r+j) := by
    rw [atCarry,atCarry,Nat.mul_add];omega
  rw [f]
  refine ⟨?_,fun s t z => under a p i _ t z⟩
  rw [projected]
  exact congrArg (start w i+·) (descend b e)

theorem connected {w i c j : Nat} {p : Program} (a : chain w p i c)
    (b : j+1<size w p i) :
    link w p (c+modulus w p i*j) (modulus w p i-1) (start w i+(size w p i-j-2)) := by
  obtain ⟨g,u⟩ := a j (by omega)
  have v := (a (j+1) b).1
  rw [Nat.mul_succ] at v
  have f := positive w p i
  refine ⟨by rw [g];omega,?_,?_⟩
  · rw [show c+modulus w p i*j+1+(modulus w p i-1)=c+(modulus w p i*j+modulus w p i)
      by omega,v];omega
  intro l h
  rw [Nat.add_assoc _ 1 l]
  exact Nat.lt_of_lt_of_le (u (1+l) (by omega) (by omega)) (Nat.le_add_right ..)

theorem growing {w i : Nat} (a : 0<w) {p : Program} (f : p.length≤i) :
    size w p i=w+i ∧ i≤start w i := by
  have x (i w : Nat) : i≤start w i := by
    induction i generalizing w with
    | zero => exact Nat.zero_le _
    | succ i ih => have u := ih (w+1);rw [start];omega
  refine ⟨?_,x i w⟩
  rw [size,List.drop_eq_nil_of_le f,top,Nat.max_eq_right (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Radix
