import Rule30.CompassQueueFlareKeyInstall

/-! A prescribed positive delay does not require evaluating the data
cell at the end of the delay. The inverse solver may be given an
arbitrary dummy continuation following the seventeen key cells. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
open Quick.Seven.Library.Steer.Back (predecessor repair)

private theorem left (x y : Row) (r : Int) (k : Nat) :
    predecessor x y r (r-↑(k+1:Nat))=
      localRule (y (r-↑k)) (predecessor x y r (r-↑k)) (predecessor x y r (r-↑k+1)) := by
  rw [predecessor,if_neg (by omega),
    show (r-(r-↑(k+1:Nat))).toNat=k+1 by omega]
  cases k with
  | zero =>
    rw [Int.natCast_zero,Int.sub_zero,predecessor,if_pos (by omega),
      predecessor,if_pos (by omega)]
    change localRule (y (r-↑(0:Nat))) (x r) (x (r+1))=_
    rw [Int.natCast_zero,Int.sub_zero]
  | succ k =>
    rw [predecessor,if_neg (by omega),show (r-(r-↑(k+1:Nat))).toNat=k+1 by omega,
      show r-↑(k+1:Nat)+1=r-↑k by omega,predecessor]
    cases k with
    | zero => rw [if_pos (by omega),Int.natCast_zero,Int.sub_zero];rfl
    | succ k =>
      rw [if_neg (by omega),show (r-(r-↑(k+1:Nat))).toNat=k+1 by omega]
      rfl

theorem identical {y z : Row} {r : Int} (h : ∀ i≤r,y i=z i) (x : Row) :
    predecessor x y r=predecessor x z r := by
  have e (k : Nat) : predecessor x y r (r-↑k)=predecessor x z r (r-↑k) ∧
      predecessor x y r (r-↑k+1)=predecessor x z r (r-↑k+1) := by
    induction k with
    | zero =>
      simp only [predecessor,Int.natCast_zero,Int.sub_zero,if_pos (by omega : r≤r),
        if_pos (by omega : r≤r+1),and_self]
    | succ k ih =>
      rw [left,left,h _ (by omega),ih.1,ih.2,show r-↑(k+1:Nat)+1=r-↑k by omega,ih.1]
      exact ⟨rfl,rfl⟩
  funext i
  by_cases b : i<r
  · have m := (e (r-i).toNat).1
    rwa [show r-↑(r-i).toNat=i by omega] at m
  rw [predecessor,if_pos (by omega),predecessor,if_pos (by omega)]

def stencil (n : Nat) (b : Bool) : Row := fun i =>
  if i<address n then bit (37+(i-address n))
  else (label (index b)).testBit (i-address n).toNat

theorem prepare (x : Row) (t n : Nat) (b : Bool) :
    load x (t+1) n b=repair x (t+1) (tap n-1) (stencil n b) := by
  have h : ∀ i≤tap n-1,destination x (t+1) n b i=stencil n b i := by
    intro i hi
    rw [destination,stencil,if_pos (by omega : i<tap n)]
  rw [load,repair,repair,identical h]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
