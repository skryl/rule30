import Rule30.TransitSweepClock

/-!
For each gate choose a launch phase where its physical pulse has
odd weight over four consecutive slots. Moving the candidate phase
through a single launch period complements the XOR of the four old
target bits. Somewhere in that interval a single physical tick must
change their XOR.
-/
namespace Rule30.Transit.Sweep

def sum (f : Nat → Bool) := f 0 ^^ f 1 ^^ f 2 ^^ f 3
def score (d : Device) (n b : Nat) := sum (fun q => line d n b q 2)
def good (d : Device) (n b : Nat) := score d n b ^^ score d n (b+1)

def pick (d : Device) (n lo : Nat) :=
  lo+Odometer.first (fun k => good d n (lo+k)) (period n-1)

variable (d : Device) (n b : Nat)

theorem score.shift : score d n (b+period n)= !score d n b := by
  have e (k : Nat) : line d n (b+period n) k 2=line d n b (k+1) 2 := by
    rw [line,line,launch.add,Nat.mul_one,launch,launch,Nat.add_right_comm b]
  have a : line d n b 4 2= !line d n b 0 2 := line.digital d n b 2 0
  rw [score,score,sum,sum,e,e,e,e]
  change (line d n b 1 2 ^^ line d n b 2 2 ^^ line d n b 3 2 ^^ line d n b 4 2)=_
  rw [a]
  exact (show ∀ a b c d : Bool, (b ^^ c ^^ d ^^ (!a))= !(a ^^ b ^^ c ^^ d) by decide) _ _ _ _

theorem good.odd : good d n b=sum (change d n b) := by
  have e (q : Nat) : line d n (b+1) q 2=hit d n b q := by
    rw [line,hit,level.next,launch,launch,show delay d n 2=flight d n by rfl,
      show b+1+period n*q+flight d n=b+period n*q+flight d n+1 by omega]
  rw [good,score,score,sum,sum,sum,e,e,e,e]
  exact (show ∀ a b c d i j k l : Bool,
    (a ^^ b ^^ c ^^ d ^^ (i ^^ j ^^ k ^^ l))=
      ((a ^^ i) ^^ (b ^^ j) ^^ (c ^^ k) ^^ (d ^^ l)) by decide) _ _ _ _ _ _ _ _

theorem pick.bounds : b≤pick d n b ∧ pick d n b<b+period n := by
  have pos := period.pos n
  have le := (Odometer.first_spec (fun k => good d n (b+k)) (period n-1)).1
  unfold pick
  omega

theorem pick.chosen : good d n (pick d n b)=true := by
  let f := fun k => good d n (b+k)
  let m := Odometer.first f (period n-1)
  obtain ⟨_,low,last⟩ := Odometer.first_spec f (period n-1)
  change f m=true
  cases e : f m with
  | true => rfl
  | false =>
    have a : m=period n-1 := last e
    have same (k : Nat) (lt : k<period n) : score d n (b+k)=score d n (b+(k+1)) := by
      have u : f k=false := by
        by_cases l : k=m
        · rwa [l]
        exact low k (by change k<m;omega)
      exact (show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ u
    have all (k : Nat) (le : k≤period n) : score d n (b+k)=score d n b := by
      induction k with
      | zero => rfl
      | succ k ih => exact (same _ le).symm.trans (ih (by omega))
    have q := all _ (Nat.le_refl _)
    rw [score.shift] at q
    simp at q

end Rule30.Transit.Sweep
