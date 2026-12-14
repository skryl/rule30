import Rule30.WatchedGates

/-!
Changing one operand sends all the information outside the initial
patch. At tick 20 the complete rows differ at one newly allocated site.
It subsequently changes the same operand location and then the decision.
-/
namespace Rule30.Watched

def flip (x : Row) (j : Int) : Row := fun i => if i=j then !x i else x i

theorem bit_flip (w i : Nat) : row (w ^^^ 2^i)=flip (row w) (2+↑i) := by
  funext j
  rw [flip]
  by_cases h : 2≤j
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,j=2+↑k := ⟨(j-2).toNat,by omega⟩
    rw [read,read,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases b : i=k
    · simp [b]
    rw [if_neg (by omega)]
    simp [b,Ne.symm b]
  rw [if_neg (by omega)]
  by_cases e : j=1
  · rw [e,row,row,edge,edge];simp [Nat.testBit_shiftLeft]
  rw [row,row,left _ _ (by omega),left _ _ (by omega)]

namespace Switch

def input (b : Bool) : Nat := if b then 0x88aa2 else 0x882a2
def atTick (b : Bool) (t : Nat) := run (row (input b)) t

private theorem check : ∀ b : Bool,
    let u := input b
    u.testBit 11=b ∧ u%2^20=u ∧
    (word u 5).testBit 31=b ∧
    (word u 14).testBit 11=(!b) ∧
    (word u 18)%16=(if b then 13 else 5) ∧
    (if b then quietFor u 26=true ∧ mark (word u 26)=true
     else quietFor u 18=true ∧ Locked (word u 18)) :=
  by unfold Locked;decide +kernel

theorem ready (b : Bool) : live (input b) 18 := by
  cases b
  · exact (checks _ _).mp (check false).2.2.2.2.2.1
  exact before ((checks _ _).mp (check true).2.2.2.2.2.1) (by decide)

theorem row_at (b : Bool) (k : Nat) (hk : k≤18) :
    atTick b (4*k)=row (word (input b) k) :=
  orbit (before (ready b) hk)

theorem load (b : Bool) : atTick b 0 13=b :=
  (read _ 11).trans (check b).1

theorem blank (b : Bool) (j : Int) (h : 22≤j) : atTick b 0 j=false := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat,j=2+↑k := ⟨(j-2).toNat,by omega⟩
  have u : input b<2^20 := by cases b <;> decide
  exact (read _ k).trans (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u
    (Nat.pow_le_pow_right (by decide) (by omega))))

theorem written (b : Bool) : atTick b 20 33=b := by
  rw [show 20=4*5 by decide,row_at b _ (by decide)]
  exact (read _ 31).trans (check b).2.2.1

theorem returns (b : Bool) : atTick b 56 13=(!b) := by
  rw [show 56=4*14 by decide,row_at b _ (by decide)]
  exact (read _ 11).trans (check b).2.2.2.1

theorem compare (b : Bool) :
    atTick b 72 2=true ∧ atTick b 72 3=false ∧
    atTick b 72 4=true ∧ atTick b 72 5=b := by
  rw [show 72=4*18 by decide,row_at b _ (by decide)]
  have z : Match (word (input b) 18) (if b then 13 else 5) 4 :=
    Match.same (check b).2.2.2.2.1
  refine ⟨(read _ 0).trans ((z _ (by decide)).trans ?_),
    (read _ 1).trans ((z _ (by decide)).trans ?_),
    (read _ 2).trans ((z _ (by decide)).trans ?_),
    (read _ 3).trans ((z _ (by decide)).trans ?_)⟩ <;> cases b <;> decide

theorem loaded : atTick true 0=flip (atTick false 0) 13 := by
  exact bit_flip (input false) 11

/-- These are ordinary unedited orbits. The only difference is at
a site twelve positions beyond the rightmost initial one. -/
theorem carried : atTick true 20=flip (atTick false 20) 33 := by
  rw [show 20=4*5 by decide,row_at true _ (by decide),row_at false _ (by decide)]
  have e : word (input true) 5=word (input false) 5 ^^^ 2^31 := by decide +kernel
  rw [e,bit_flip];rfl

theorem reports : first (input true) 108 := by
  rw [first_iff]
  have a : quietFor (input true) 26=true ∧ mark (word (input true) 26)=true :=
    (check true).2.2.2.2.2
  exact ⟨26,rfl,(checks _ _).mp a.1,a.2⟩

theorem suspended : ¬ alarm.eventually (row (input false)) :=
  Watched.suspended _ _ (ready false) (check false).2.2.2.2.2.2

theorem decision (b : Bool) : alarm.eventually (atTick b 20) ↔ b=true := by
  cases b
  · constructor
    · rintro ⟨t,p⟩
      exact False.elim (suspended ⟨20+t,by rw [run_add];exact p⟩)
    intro e;cases e
  constructor
  · exact fun _ => rfl
  exact fun _ => ⟨88,by rw [atTick,←run_add];exact reports.1⟩

end Switch
end Rule30.Watched
