import Rule30.CompassGrowthCounterArmsRace

/-!
For this program, a one-site edit changes the selected arithmetic
order at any round boundary. It changes the eventual detector answer
exactly from the time the first register runs out.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms.Race
open Stop (detector)

variable (m : Money) (b : Bool) (n : Nat)

theorem different (q : Phase 1) : ops program b q≠ops program (!b) q := by
  exact (by decide : ∀ u : Bool,∀ i : Phase 1,ops program u i≠ops program (!u) i) b q

theorem rounds :
    memory (ops program b) m (n*2)=⟨m.x-n,m.y-n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul,cycle,ih]
    cases b <;> change Money.mk (m.x-n-1) (m.y-n-1)=_ <;> congr 1 <;> omega

theorem known : candidate program m (n*2) b=here 0 b (m.x-n) (m.y-n) := by
  rw [candidate,rounds,entry];rfl

theorem admitted (h : n≤bound 1 m) : Start program m (n*2) :=
  ⟨valid,entry n,Nat.mul_le_mul_right 2 h⟩

theorem verdict (v : Bool) (h : n≤bound 1 m) :
    detector.eventually (edited program m b (n*2) v) ↔ wins (here 0 v (m.x-n) (m.y-n)) := by
  rw [←(edit program m b (admitted m n h) v).equivalent,known]

def bit := wire 1 m (row program m b) 0 (n*2)
def flipped := edited program m b (n*2) (!(bit m b n))

theorem unchanged (h : n≤bound 1 m) :
    detector.eventually (edited program m b (n*2) (bit m b n)) ↔
      detector.eventually (row program m b) := by
  have e : edited program m b (n*2) (bit m b n)=run (row program m b) (n*2) := by
    funext i
    rw [edited,Growth.replace]
    split
    · rename_i d;rw [d];rfl
    rfl
  rw [e]
  constructor
  · rintro ⟨i,g⟩
    exact ⟨n*2+i,by rw [run_add];exact g⟩
  rintro ⟨i,g⟩
  have a : n*2≤i := by
    apply Nat.le_of_not_lt
    intro l
    exact Line.quiet (stream program m) (count 1 m) b
      (Nat.le_of_lt (Nat.lt_trans l (admitted m n h).through)) g
  exact ⟨i-n*2,by rw [←run_add,Nat.add_sub_of_le a];exact g⟩

theorem washed (h : n≤bound 1 m) (l : n<min m.x m.y) :
    detector.eventually (flipped m b n) ↔ detector.eventually (row program m b) := by
  rw [←unchanged m b n h,flipped,verdict _ _ _ _ h,verdict _ _ _ _ h,
    show m.x-n=m.x-n-1+1 by omega,show m.y-n=m.y-n-1+1 by omega,wash,wash]

theorem reversed (h : n≤bound 1 m) (l : min m.x m.y≤n) :
    detector.eventually (flipped m b n) ↔ ¬detector.eventually (row program m b) := by
  rw [←unchanged m b n h,flipped,verdict _ _ _ _ h,verdict _ _ _ _ h]
  by_cases e : m.x≤n
  · rw [show m.x-n=0 by omega,zero,zero]
    cases bit m b n <;> simp
  rw [show m.y-n=0 by omega,parity,parity]
  cases bit m b n <;> simp

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms.Race
