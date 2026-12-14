import Rule30.CompassSweepRaw

/-!
A comparison of two ordinary unedited inputs. Toggling rank bit
k+2 changes only records k+1 and k+2. It leaves lower addresses
and commands untouched until a stage actually tests that bit.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep
open Gray (state)

def twin (n k : Nat) := n ^^^ 2^(k+2)

theorem toggle (n k i : Nat) :
    (twin n k).testBit i=(n.testBit i ^^ decide (k+2=i)) := by
  rw [twin,Nat.testBit_xor,Nat.testBit_two_pow]

theorem away {n k i : Nat} (h : i≠k+2) : (twin n k).testBit i=n.testBit i := by
  rw [toggle,decide_eq_false (Ne.symm h),Bool.xor_false]

theorem records (n k i : Nat) :
    (state (twin n k)).record i=
      (((state n).record i ^^ decide (i=k+2)) ^^ decide (i=k+1)) := by
  rw [Gray.record,Gray.record,toggle,toggle,show decide (k+2=i)=decide (i=k+2) from
    decide_eq_decide.mpr eq_comm,show decide (k+2=i+1)=decide (i=k+1) from
      decide_eq_decide.mpr (by omega)]
  exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d))=(((a ^^ c) ^^ b) ^^ d)
    by decide) _ _ _ _

theorem earlier {n k : Nat} (p : target n≤k+1) (z : k<target n → n.testBit k=true) :
    target n≤target (twin n k) := by
  by_cases h : target (twin n k)<target n
  · obtain ⟨a,b⟩ := valid (twin n k)
    rw [away (by omega)] at a
    by_cases v : k=target (twin n k)
    · have u := z (by omega)
      rw [←v,u] at a
      contradiction
    rw [away (by omega)] at b
    have := minimal a b
    omega
  omega

theorem sameTarget {n k : Nat} (p : target n≤k+1) (v : target n≠k)
    (z : k<target n → n.testBit k=true) : target (twin n k)=target n := by
  refine Nat.le_antisymm (minimal ?_ ?_) (earlier p z)
  · rw [away (by omega),(valid n).1]
  rw [away (by omega),(valid n).2]

theorem kept {n k : Nat} (p : target n<k) : target (twin n k)=target n :=
  sameTarget (by omega) (by omega) (by omega)

theorem both {n k : Nat} (h : crest n k) : target (twin n k)=k+1 := by
  have a := h.2
  rw [sameTarget (by omega) (by omega) (fun _ => (after h.1 h.2).1),a]

theorem prefixSame (n : Nat) {k i : Nat} (h : i≤k+2) :
    zeros (twin n k) i=zeros n i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [more,more,ih (by omega),away (by omega)]

theorem paired {n k : Nat} (h : target (twin n k)=target n) :
    step (twin n k)=twin (step n) k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [flip,h,toggle,toggle,flip]
  exact (show ∀ a b c : Bool, ((a ^^ b) ^^ c)=((a ^^ c) ^^ b) by decide) _ _ _

end Rule30.Rotor.Front.Pair.Compass.Sweep
