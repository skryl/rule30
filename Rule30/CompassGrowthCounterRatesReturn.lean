import Rule30.CompassGrowthCounterRatesReverse

/-!
The last withdrawal of an odd leg is the very gate whose output
becomes the next payment rate. Its high zero pin and control bit
occupy the actual three-cell neighborhood.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates

theorem odd_length (n : Nat) (a : odd n=true) : (pull n).length=spent n+1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => cases a
    | 1 => rfl
    | n+2 =>
      have e : odd n=true := by rw [odd,show n%2=(n+2)%2 by omega];exact a
      rw [pull,List.length_append,passes,List.length_replicate,ih n (by omega) e]
      unfold spent;omega

theorem positive {n : Nat} (a : odd n=true) : 0<n := by
  cases n with
  | zero => cases a
  | succ => omega

theorem Visit.returned {x y n : Nat} {ps : List Pins} (r : Visit x y ps n) (b : Bool)
    (a : odd n=true) :
    let v := wire x y b ps.length
    let t := ps.length+(push n).length+spent n
    let z := run (row x y b) t
    let j := site (count x y) t
    let u := t+1+(push (n/2)).length
    state x y b t=config (.drain .odd) v (n/2) 0 ∧
      z (j-2)=true ∧ z (j-1)=false ∧ z j=v ∧ step z (j-1)=(!v) ∧
      state x y b (t+1)=start (n/2) (step z (j-1)) ∧
      state x y b u=summit (n/2) (step z (j-1)) := by
  have e : (ps++leg n).length=ps.length+(push n).length+spent n+1 := by
    rw [List.length_append,leg,List.length_append,odd_length n a]
    omega
  have g := r.withdrawal (r:=n) (s:=0) b
  have f : testAt true n=.drain .odd := by
    rw [testAt,if_neg (Nat.ne_of_gt (positive a)),if_pos a]
  dsimp only at g
  rw [f,Nat.add_zero,Nat.mul_zero,if_pos rfl] at g
  obtain ⟨q,c,d,u,w⟩ := g
  have r' := r.following (positive a)
  have s : wire x y b (ps++leg n).length= !(wire x y b ps.length) := by
    rw [List.length_append,r.choice b (positive a),a,Bool.xor_true]
  have j := r'.arrived b
  rw [←r'.selected b,s,e] at j
  have l := (r'.earned b).1
  rw [s,e] at l
  dsimp only
  rw [w]
  exact ⟨q,c,d,u,rfl,j,l⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
