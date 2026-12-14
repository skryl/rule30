import Rule30.CompassSweepTarget

/-!
One command complements a prefix of the binary rank. Thus exactly
one record of the interleaved Gray words changes, regardless of
the number of addresses in the search.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep
open Gray (state index Words)

theorem flip (n i : Nat) :
    (step n).testBit i=(n.testBit i ^^ decide (i≤target n)) := by
  rw [step,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    show decide (i<target n+1)=decide (i≤target n) from decide_eq_decide.mpr (by omega)]

theorem lower {n i : Nat} (h : i≤target n) : (step n).testBit i=(!n.testBit i) := by
  rw [flip,decide_eq_true h];simp

theorem upper {n i : Nat} (h : target n<i) : (step n).testBit i=n.testBit i := by
  rw [flip,decide_eq_false (by omega)];simp

theorem change (n i : Nat) :
    (state (step n)).record i=((state n).record i ^^ decide (i=target n)) := by
  rw [Gray.record,Gray.record,flip,flip]
  by_cases h : i<target n
  · rw [decide_eq_true (by omega),decide_eq_true (by omega),decide_eq_false (by omega)]
    simp
  by_cases p : i=target n
  · rw [decide_eq_true (by omega),decide_eq_false (by omega),decide_eq_true p]
    simp
  rw [decide_eq_false (by omega),decide_eq_false (by omega),decide_eq_false p]
  simp

theorem update (n : Nat) : next (state n)=state (step n) := by
  apply Words.exact
  intro i
  rw [next,Gray.rankAt,Words.toggled,change]

theorem advance (u : Words) : (next u).rank=step u.rank := by
  have e := update u.rank
  rw [Gray.atRank] at e
  rw [e,Gray.rankAt]

theorem alters (n i : Nat) :
    mismatch (step n) i=((mismatch n i ^^ decide (i=target n)) ^^ decide (i+1=target n)) := by
  rw [mismatch,mismatch,change,change]
  exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d))=(((a ^^ c) ^^ b) ^^ d)
    by decide) _ _ _ _

theorem creates (n : Nat) : mismatch (step n) (target n)=true := by
  rw [alters,equal];simp

theorem ends {n j : Nat} (h : j=index n) (s : j=target n) : step n=n+1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  obtain ⟨m,u⟩ := Gray.boundary n
  rw [←h] at u
  by_cases a : i≤j
  · obtain ⟨v,w⟩ := (Gray.bits u i).1 a
    rw [lower (by omega),v,w]
    by_cases b : i=j
    · simp [b]
    simp [b,show i<j by omega]
  rw [upper (by omega),(Gray.bits u i).2 (by omega)]

theorem promote {n j : Nat} (h : j=index n) (p : j<target n) :
    target (n+2^j)=target n := by
  let m := n+2^j
  have u : j+1≤index m := (Gray.promoted h).1
  have v := begins m
  have e (i : Nat) (hi : j<i) : m.testBit i=n.testBit i := by
    rw [show m=n+2^j from rfl,Gray.bitShift h,decide_eq_false (by omega),Bool.xor_false]
  apply Nat.le_antisymm
  · apply minimal (n:=m)
    · rw [e _ p,(valid n).1]
    rw [e _ (by omega),(valid n).2]
  apply minimal (i:=target m)
  · rw [←e _ (by omega),(valid m).1]
  rw [←e _ (by omega),(valid m).2]

end Rule30.Rotor.Front.Pair.Compass.Sweep
