import Rule30.CompassGrowthCounterSwitchParity

/-!
The exact causal frontier of the example. Every flip before the
last positive Y decrement washes out. Starting with that very
decrement's output, every successive write reverses the final
answer when flipped. All times refer to ordinary Rule 30 ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch.Parity
open Stop (detector)

variable (m : Money) (b : Bool) (t : Nat)

theorem pairs (n : Nat) :
    memory (operations program) m (n*2)=⟨m.x-n,m.y-n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul,cycle,ih]
    change Money.mk (m.x-n-1) (m.y-n-1)=_
    congr 1 <;> omega

theorem view :
    candidate program m t b=here (slot 1 t) b (m.x-((t+1)/2)) (m.y-t/2) := by
  let n := t/2
  rcases show t=n*2 ∨ t=n*2+1 by unfold n;omega with a|a
  · have d : (t+1)/2=n := by omega
    rw [candidate,show (t+1)/2=n from d,show t/2=n from rfl]
    have g := pairs m n
    rw [←a] at g
    rw [g];rfl
  have d : (t+1)/2=n+1 := by omega
  have f : memory (operations program) m t=⟨m.x-n-1,m.y-n⟩ := by
    rw [a,cycle,pairs];rfl
  rw [candidate,d,show t/2=n from rfl,f]
  rfl

theorem late (q : Phase 1) (v : Bool) (x : Nat) :
    wins (here q v x 0) ↔ v=decide (x%2=1) := by
  rcases (by decide : ∀ u : Phase 1,u=0 ∨ u=1) q with a|a
  · rw [a,parity]
  rw [a,second,parity]

theorem early (q : Phase 1) (v : Bool) (x y : Nat) :
    wins (here q v x (y+1)) ↔ wins (here q (!v) x (y+1)) := by
  rcases (by decide : ∀ u : Phase 1,u=0 ∨ u=1) q with a|a
  · rw [a,difference,difference]
  rw [a,reset,reset]

theorem unchanged (h : t≤endCycle 1 m) :
    detector.eventually (edited program m b t (wire program m b t)) ↔
      detector.eventually (row program m b) := by
  have e : edited program m b t (wire program m b t)=run (row program m b) t := by
    funext i
    rw [edited,Growth.replace]
    split
    · rename_i d;rw [d];rfl
    rfl
  rw [e]
  constructor
  · rintro ⟨i,g⟩
    exact ⟨t+i,by rw [run_add];exact g⟩
  rintro ⟨i,g⟩
  have a : t≤i := by
    apply Nat.le_of_not_lt
    intro l
    exact Line.quiet (stream program m) (count 1 m) b
      (Nat.le_trans (Nat.le_trans (Nat.le_of_lt l) h) (through _)) g
  exact ⟨i-t,by rw [←run_add,Nat.add_sub_of_le a];exact g⟩

def flipped := edited program m b t (!(wire program m b t))

theorem washed (h : t≤endCycle 1 m) (l : t<2*m.y) :
    detector.eventually (flipped m b t) ↔ detector.eventually (row program m b) := by
  rw [←unchanged m b t h,flipped,←rerouted _ _ _ _ _ h,←rerouted _ _ _ _ _ h,view,view]
  have a : m.y-t/2=m.y-t/2-1+1 := by omega
  rw [a]
  exact (early _ _ _ _).symm

theorem reversed (h : t≤endCycle 1 m) (l : 2*m.y≤t) :
    detector.eventually (flipped m b t) ↔ ¬detector.eventually (row program m b) := by
  rw [←unchanged m b t h,flipped,←rerouted _ _ _ _ _ h,←rerouted _ _ _ _ _ h,view,view,
    show m.y-t/2=0 by omega]
  change wins _ ↔ ¬wins _
  rw [late,late]
  cases wire program m b t <;> simp

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch.Parity
