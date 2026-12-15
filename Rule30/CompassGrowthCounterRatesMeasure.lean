import Rule30.CompassGrowthCounterRatesVisit

/-!
At every group boundary the amount is literally one or three
times the remaining normalized count. The raw pin is its zero
test, and its arrival complements the current control site.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates

def spent (r : Nat) := 3*r+r/2

def testAt (first : Bool) (r : Nat) :=
  if r=0 then group first else if odd r then Phase.drain .odd else group false

theorem measure (r s x : Nat) (first b : Bool) :
    Path (config (group first) b x (rate b*(r+s))) (passes (spent r))
      (config (testAt first r) b (x+r/2) (rate b*s)) := by
  induction r using Nat.strongRecOn generalizing x first with
  | ind r ih =>
    match r with
    | 0 => rw [Nat.zero_add];exact .done _
    | 1 => rw [Nat.add_comm 1];exact takeOne b x s first
    | r+2 =>
      have e : testAt first (r+2)=testAt false r := by
        cases r with
        | zero => rfl
        | succ r =>
          simp [testAt,odd,show (r+1+2)%2=(r+1)%2 by omega]
      rw [e,show x+(r+2)/2=x+1+r/2 by omega,show r+2+s=(r+s)+1+1 by omega,
        show spent (r+2)=7+spent r by unfold spent;omega,passes,←List.replicate_append_replicate]
      exact (takeOne b x (r+s+1) first).append
        ((payOne b x (r+s)).append (ih r (by omega) (x+1) false))

theorem afterGroups (r s : Nat) (b : Bool) :
    atTime (summit (r+s) b) (spent r)=config (testAt true r) b (r/2) (rate b*s) := by
  have a := (measure r s 0 true b).reaches
  rw [passes,List.length_replicate,Nat.zero_add] at a
  exact a

theorem collected (r s : Nat) (b : Bool) :
    let c := config (testAt true r) b (r/2) (rate b*s)
    flag c=decide (s=0) ∧ label c=b ∧ label (next c)=if s=0 then !b else b := by
  by_cases e : r=0 <;> cases f : odd r <;> cases b <;> cases s <;>
    simp [testAt,e,f,rate,Nat.mul_succ] <;> exact ⟨rfl,rfl,rfl⟩

theorem remains (n : Nat) : spent n<(pull n).length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => decide
    | n+2 =>
      have a := ih n (by omega)
      rw [pull,List.length_append,passes,List.length_replicate]
      unfold spent at *
      omega

theorem sufficient (r s : Nat) :
    (push (r+s)).length+spent r<(chain (r+s)).length := by
  have a := remains (r+s)
  have d : spent r≤spent (r+s) := by unfold spent;omega
  have l : (leg (r+s)).length≤(chain (r+s)).length := by
    cases r+s <;> rw [chain] <;> simp
  rw [leg,List.length_append] at l
  omega

theorem Visit.withdrawal {x y : Nat} {ps : List Pins} {r s : Nat} (v : Visit x y ps (r+s))
    (b : Bool) :
    let c := wire x y b ps.length
    let t := ps.length+(push (r+s)).length+spent r
    let z := run (row x y b) t
    let j := site (count x y) t
    state x y b t=config (testAt true r) c (r/2) (rate c*s) ∧
      z (j-2)=decide (s=0) ∧ z (j-1)=false ∧ z j=c ∧
      step z (j-1)=if s=0 then !c else c := by
  let t := ps.length+(push (r+s)).length+spent r
  have a : t<count x y := by
    rw [v.size];unfold t;have := sufficient r s;omega
  have u := (v.earned b).1
  have d : state x y b t=config (testAt true r) (wire x y b ps.length) (r/2)
      (rate (wire x y b ps.length)*s) := by
    unfold t state
    unfold state at u
    rw [Rates.split,u,afterGroups]
  have f := physical x y b a
  dsimp only at f
  rw [d,(collected r s _).1,(collected r s _).2.1,(collected r s _).2.2] at f
  exact ⟨d,f⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
