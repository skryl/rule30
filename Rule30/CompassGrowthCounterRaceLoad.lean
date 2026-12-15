import Rule30.CompassGrowthCounterRaceLayer

/-!
When the new X test reads zero, n actual INC X instructions refill
it. At the entry of the next comparison, the same row carries the
fresh X and the unspent Y, with no change to any cell.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Layer
open Stop (detector)

def spend (n m : Nat) := if m<n then m+1 else 286*fee n

theorem firstTime (n : Nat) : 0<spend n 0 ∧ spend n 0≤286*fee n := by
  unfold spend fee
  split <;> omega

theorem later {n m : Nat} (l : m<n) :
    m+1<spend n (m+1) ∧ spend n (m+1)≤286*fee n := by
  unfold spend fee
  split <;> omega

variable {s u w : Nat} (d : Device s u w) (n : Nat)

inductive Rel : State d n → Row → Prop where
  | left (a b i x y : Nat) (l : a=i+(u+fee n)+s*(x+(n+w))) (m : b=i+(u+fee n)+s*y) :
      Rel (first d n x y) (run (seed a b) (286*i))
  | right (a b i x y : Nat) (l : a=i+s*(x+1+(n+w))) (m : b=i+s*y) :
      Rel (second d n x y) (run (seed a b) (286*i))
  | load (a b i y m : Nat) (l : a=i+(u+fee n)+s*(n+w)) (h : b=i+(u+fee n)+s*y)
      (p : m<n) : Rel (filling d n m y) (run (seed a b) (286*i+(m+1)))
  | tail (c : Two.Config d.Q) (z : Row) (h : d.simulation.Rel c z) : Rel (lift d n c) z

variable {a b i y m : Nat}

theorem loaded (l : a=i+(u+fee n)+s*(n+w)) (h : b=i+(u+fee n)+s*y) (g : m≤n) :
    Rel d n (filling d n m y) (run (seed a b) (286*i+spend n m)) := by
  by_cases p : m<n
  · rw [spend,if_pos p]
    exact .load _ _ _ _ _ l h p
  rw [show m=n by omega,spend,if_neg (by omega),
    show 286*i+286*fee n=286*(i+fee n) by omega,filling,select,dif_neg (by omega)]
  exact .tail ⟨d.startLabel,n,y⟩ _ (d.beginAt a b (i+fee n) n y (by omega) (by omega))

theorem fillStep (l : a=i+(u+fee n)+s*(n+w)) (h : b=i+(u+fee n)+s*y) (p : m<n) :
    let z := run (seed a b) (286*i+(m+1))
    let t := spend n (m+1)-(m+1)
    0<t ∧ Rel d n (Two.step (table d n) (filling d n m y)) (run z t) ∧
      ∀ j<t, ¬detector.fires (run z j) := by
  obtain ⟨c,e⟩ := later p
  dsimp only
  refine ⟨by omega,?_,?_⟩
  · rw [up d n p,←run_add,show 286*i+(m+1)+(spend n (m+1)-(m+1))=286*i+spend n (m+1)
      by omega]
    exact loaded d n l h (by omega)
  intro j hj
  rw [←run_add]
  exact safe (by unfold due;omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Layer
