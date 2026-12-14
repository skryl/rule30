import Rule30.QuickLibraryStation

/-!
The selected cell at offset 1 directly controls the following copy
and carry. The sum and the selected cell together encode the entire
dependence of that row on the second input. The comparison replacing
those two cells is therefore the same row one gets from changing
just that record at initialization.
-/
namespace Rule30.Quick.Seven.Library.Train

def alt (p : Tape) (i : Int) (c : Bool) : Tape :=
  fun n => if n=i then ((p i).1,c) else p n

def choose (s : Int) (a : Bool) : Int := s+↑(address a)+1

def supply (z : Row) (s : Int) (a c : Bool) : Row :=
  fun j => if j=choose s a then !c else z j

def replace (z : Row) (s : Int) (a c : Bool) : Row :=
  fun j => if j=s+216 then a ^^ c else supply z s a c j

private theorem port (a b c : Bool) : ∀ j : Fin 300,
    (belt.image (a,c) 1).testBit j.val =
    if j.val=215 then a ^^ c else if j.val=address a then !c
    else (belt.image (a,b) 1).testBit j.val := by
  cases a <;> cases b <;> cases c <;> decide +kernel

def phase (p : Tape) (k : Nat) := run (belt.row p) (15*k+1)

private theorem cell (p : Tape) (k : Nat) (i : Int) (j : Nat) (l : j<300) :
    phase p k (position i k+↑j+1)=(belt.image (p i) 1).testBit j := by
  rw [phase,run_add]
  exact column p i k 1 j (by omega)

theorem rewrite (p : Tape) (k : Nat) (i : Int) (c : Bool) :
    replace (phase p k) (position i k) (p i).1 c=phase (alt p i c) k := by
  funext y
  let m := y-15*↑k-1
  let n := -(m/300)
  let j := (m%300).toNat
  have l : j<300 := by unfold j;omega
  have d : address (p i).1<300 := by unfold address;split <;> decide
  rw [show y=position n k+↑j+1 by unfold position n j m;omega,
    replace,supply,choose,cell _ k n j l,cell _ k n j l]
  by_cases e : n=i
  · subst i
    simp only [alt,if_pos rfl,
      show position n k+↑j+1=position n k+216 ↔ j=215 by omega,
      show position n k+↑j+1=position n k+↑(address (p n).1)+1 ↔ j=address (p n).1 by omega]
    exact (port (p n).1 (p n).2 c ⟨j,l⟩).symm
  rw [if_neg (by unfold position;omega),if_neg (by unfold position;omega),
    alt,if_neg e]

theorem preserved (p : Tape) (k : Nat) (i : Int) (c : Bool) (j : Nat) :
    run (replace (phase p k) (position i k) (p i).1 c) (14+15*j)=
    run (belt.row (alt p i c)) (15*(k+1+j)) := by
  rw [rewrite,phase,←run_add,show 15*k+1+(14+15*j)=15*(k+1+j) by omega]

theorem reports (p : Tape) (k : Nat) (i : Int) (c : Bool) (t : Nat) :
    marker.fires (run (replace (phase p k) (position i k) (p i).1 c) t) ↔
      ∃ n : Nat, 15*k+1+t=300*n+7 ∧ alt p i c n=(true,true) := by
  rw [rewrite,phase,←run_add,exactCarry]

def near (z : Row) (s : Int) (a b : Bool) :=
  z (s+212)=a ∧ z (s+213)=(!(a && b)) ∧ z (s+214)=a ∧ z (s+215)=(a || !b) ∧
  z (s+216)=(a ^^ b)

theorem wires (p : Tape) (k : Nat) (i : Int) :
    near (phase p k) (position i k) (p i).1 (p i).2 := by
  have e : ∀ (a b : Bool),
      (belt.image (a,b) 1).testBit 211=a ∧
      (belt.image (a,b) 1).testBit 212=(!(a && b)) ∧
      (belt.image (a,b) 1).testBit 213=a ∧
      (belt.image (a,b) 1).testBit 214=(a || !b) ∧
      (belt.image (a,b) 1).testBit 215=(a ^^ b) := by decide +kernel
  have g (j : Int) (lo : 1≤j) (hi : j≤300) :
      phase p k (position i k+j)=(belt.image (p i) 1).testBit (j-1).toNat := by
    rw [show position i k+j=position i k+↑(j-1).toNat+1 by omega,cell _ _ _ _ (by omega)]
  unfold near
  simp (disch := decide) only [g]
  exact e _ _

private theorem readback {z : Row} {s : Int} {a b : Bool} (h : near z s a b) (c : Bool) :
    let u := supply z s a c
    run u 1 (s+214)=c ∧ run u 2 (s+214)=(a && c) := by
  obtain ⟨q,r,w,x,y⟩ := h
  dsimp only
  simp only [run,step,show s+214-1=s+213 by omega,show s+214+1=s+215 by omega,
    show s+213-1=s+212 by omega,show s+213+1=s+214 by omega,show s+215-1=s+214 by omega,
    show s+215+1=s+216 by omega,supply]
  cases a <;> cases b <;> cases c <;>
    simp [choose,address,Int.add_assoc,Int.add_right_inj,q,r,w,x,y,localRule]

theorem selected (p : Tape) (k : Nat) (i : Int) (c : Bool) :
    let s := position i k
    let u := supply (phase p k) s (p i).1 c
    run u 1 (s+214)=c ∧ run u 2 (s+214)=((p i).1 && c) :=
  readback (wires p k i) c

end Rule30.Quick.Seven.Library.Train
