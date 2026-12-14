import Rule30.QuickReturn

/-!
A three-cell stationary detector reports zero at a transfer.
The variable duration from one transfer to the next is internal
to Rule 30. Only the output test appears in the source machine.
-/
namespace Rule30.Quick.Return

def stop (x : Nat) : Prop := x.testBit 3=false

theorem zero (x : Nat) : done x ↔ transfer x=true ∧ stop x := by
  unfold done mark transfer stop enable operand augend addend
  generalize x.testBit 0=a;generalize x.testBit 2=b
  generalize x.testBit 3=c;generalize x.testBit 4=d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem first_alarm {x : Nat} (a : AtPort x) {t : Nat} (l : t<8*span x) :
    alarm.fires (run (row x) t) ↔ t=7 ∧ stop x := by
  rw [a.1.reports];constructor
  · rintro ⟨n,e,h⟩
    have c := (zero _).mp h
    by_cases z : n=0
    · subst n;exact ⟨e,c.2⟩
    have bad := (returns a.1).2.2.2 n (by omega) (by omega)
    rw [c.1] at bad;contradiction
  rintro ⟨rfl,h⟩
  exact ⟨0,rfl,(zero x).mpr ⟨a.2,h⟩⟩

def machine : Simulation jump stop alarm where
  Rel x y := AtPort x ∧ y=row x
  finish := by
    rintro x _ ⟨a,rfl⟩ h
    have b := (returns a.1).1
    exact ⟨7,(first_alarm a (by omega : 7<8*span x)).mpr ⟨rfl,h⟩⟩
  advance := by
    rintro x _ ⟨a,rfl⟩ h
    have u := returns a.1
    refine ⟨8*span x,by omega,⟨u.2.2.1,by rw [a.1.round,word_jump]⟩,?_⟩
    intro t l p
    exact h ((first_alarm a l).mp p).2

theorem correct {x : Nat} (r : Ready x) :
    Halts jump stop (locate x) ↔ alarm.eventually (row x) := by
  obtain ⟨_,p,s⟩ := seek r
  rw [machine.correct (show machine.Rel (locate x) (row (locate x)) from ⟨p,rfl⟩)]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨8*delay x+t, by rw [run_add,r.round]; exact h⟩
  rintro ⟨t,h⟩
  have l : 8*delay x≤t := by
    apply Classical.byContradiction
    intro k
    obtain ⟨n,e,v⟩ := (r.reports _).mp h
    have a := s n (by omega)
    rw [((zero _).mp v).1] at a;contradiction
  refine ⟨t-8*delay x,?_⟩
  rw [locate,←r.round,←run_add,Nat.add_sub_of_le l];exact h

end Rule30.Quick.Return
