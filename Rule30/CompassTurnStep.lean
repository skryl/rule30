import Rule30.CompassTurnLogic

/-!
On the long branch the intermediate change of the first record
is undone. The second record keeps the result of its actual write.
The proof compares every bit, including the prefix skipped on return.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Turn
open Gray (Words state index selected boundary)

theorem binary {n j : Nat} (h : 2^(j+1) ∣ n) (i : Nat) :
    (n+2^j).testBit i=(n.testBit i ^^ decide (i=j)) := by
  obtain ⟨k,rfl⟩ := h
  have p := Nat.two_pow_pos j
  rw [Nat.testBit_two_pow_mul_add k (show 2^j<2^(j+1) by rw [Nat.pow_succ];omega),
    Nat.testBit_two_pow_mul]
  by_cases e : i<j+1
  · rw [if_pos e,Nat.testBit_two_pow,decide_eq_false (by omega : ¬i≥j+1)]
    simp [eq_comm]
  rw [if_neg e,decide_eq_true (by omega : i≥j+1),decide_eq_false (by omega : i≠j)]
  simp

theorem reset {n j : Nat} (h : 2^(j+1) ∣ n) (i : Nat) :
    (state (n+2^j)).record i=
      (((state n).record i ^^ decide (i=j)) ^^ decide (i+1=j)) := by
  rw [Gray.record,Gray.record,binary h,binary h]
  exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d))=(((a ^^ c) ^^ b) ^^ d)
    by decide) _ _ _ _

theorem far {n j : Nat} (h : j=index n) (b : branch n j=true) (i : Nat) :
    (state (trial n j 1)).record i=((state n).record i ^^ decide (i=j+1)) := by
  have a := (promoted h b).1
  have u := (Gray.reached _ _).mpr (Nat.le_of_eq a)
  rw [trial,Nat.mul_one,Nat.pow_succ,show n+1+2^j*2=n+2^j+1+2^j by omega,
    reset u,Gray.change,Gray.restoredInterval h,←a]
  exact (show ∀ x y z t : Bool, (((((x ^^ y) ^^ z) ^^ t) ^^ y) ^^ z)=(x ^^ t)
    by decide) _ _ _ _

theorem change (n i : Nat) :
    (state (step n)).record i=((state n).record i ^^ decide (i=target n)) := by
  rw [step,target]
  cases b : branch n (index n)
  · simpa [trial] using Gray.change n i
  exact far rfl b i

theorem update (n : Nat) : next (state n)=state (step n) := by
  apply Words.exact
  intro i
  rw [next,Gray.rankAt,Words.toggled,change]

theorem advance (u : Words) : (next u).rank=step u.rank := by
  have e := update u.rank
  rw [Gray.atRank] at e
  rw [e,Gray.rankAt]

theorem retained (u : Words) (k : Nat) :
    (next u).record k=(u.record k ^^ decide (k=target u.rank)) :=
  u.toggled _ _

theorem acts (u : Words) :
    let j := index u.rank
    next u=if !u.record j && !u.record (j+1) then u.toggle (j+1) else u.toggle j := by
  rw [next,target,inputs rfl,Gray.atRank]
  dsimp only
  cases u.record (index u.rank) <;> cases u.record (index u.rank+1) <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Turn
