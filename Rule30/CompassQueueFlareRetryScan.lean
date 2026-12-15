import Rule30.CompassQueueFlareRetryDuet

/-! Check every finite-prefix sample and extend the conclusion
through the infinite steering tail. The packed state represents
the entire half line from site −10. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Duet
open Fast (Top)
open Center.Reverse (word)

def signal (a b : Bool) (t : Nat) := (a && t==221) || (b && t==2936)
def seen (z : Nat) := (z>>>302)%8192==141

def scan (a b : Bool) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,t,z => (seen z==signal a b t) && scan a b k (t+1) (Watched.tick (edge t) z)

def orbit (z : Nat) : Nat → Nat
  | 0 => seed z
  | k+1 => Watched.tick (edge k) (orbit z k)

variable {x : Row} {d z k : Nat} {a b : Bool}

def Along (x : Row) (d : Nat) := ∀ u,Wind (run x u) (d+u)

theorem normal (z : Nat) : Along (put z) 0 := by
  intro u
  rw [Nat.zero_add]
  exact cold (prepared _) _

theorem follow (z t : Nat) : Top (run (put z) t) (-10) (orbit z t) := by
  induction t with
  | zero => exact beginTop z
  | succ t ih => exact nextTop (cold (prepared z) t) ih

theorem still (z t j : Nat) : Top (Copy.flip (run (put z) t) ↑j) (-10)
    (orbit z t ^^^ 2^(j+10)) := by
  intro i
  rw [Copy.flip,follow z t i,Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rename_i h
    rw [decide_eq_true (by omega),Bool.xor_true]
  rename_i h
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem active (h : Top x (-10) z) : alarm.fires x ↔ seen z=true := by
  rw [fires,show (292:Int)= -10+↑(302:Nat) by decide,
      Rounds.packed (h.higher 302),seen,beq_iff_eq]

theorem through (g : Along x d) (h : Top x (-10) z) (q : scan a b k d z=true) :
    ∀ u<k,alarm.fires (run x u) ↔ signal a b (d+u)=true := by
  induction k generalizing x d z with
  | zero => intro _ l;omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true,beq_iff_eq] at q
    intro u hu
    cases u with
    | zero => rw [run,active h,q.1,Nat.add_zero]
    | succ u =>
      have w : Along (run x 1) (d+1) := by
        intro i
        rw [←run_add,Nat.add_assoc]
        exact g _
      rw [show u+1=1+u by omega,run_add,←Nat.add_assoc]
      exact ih w (nextTop (g 0) h) q.2 u (by omega)

theorem checked (g : Along x d) (h : Top x (-10) z)
    (q : scan a b (3465-d) d z=true) (u : Nat) :
    alarm.fires (run x u) ↔ (a=true ∧ d+u=221) ∨ (b=true ∧ d+u=2936) := by
  by_cases l : d+u<3465
  · rw [through g h q u (by omega),signal]
    simp
  exact iff_of_false (permanent (g u) (by omega)) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Duet
