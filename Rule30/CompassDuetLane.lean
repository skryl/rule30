import Rule30.CompassDuetTrace

/-!
One low binary Radix digit D before an arbitrary high program.
The faster sequence selects the same ranks with Gray record zero
equal to one. At successive X it takes either one or three of the
ordinary command intervals.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Radix (Program rank)
open Gray (gray index Words)

def upper (p : Program) (x : Nat) := rank 3 p x
def entry (p : Program) (c : Nat) := rank 2 (1::p) c
def slot (p : Program) (x : Nat) := 2*x+((upper p x).testBit 0).toNat
def direct (p : Program) (x : Nat) := entry p (slot p x)
def high (n : Nat) := Radix.value 3 (n >>> 3)
def bit (n : Nat) := (gray n).testBit 0
def values (n : Nat) : Words := ⟨high n,(!bit n).toNat⟩

theorem reverse (p : Program) (x : Nat) :
    (upper p (x+1)).testBit 0=(!(upper p x).testBit 0) :=
  Radix.opposite (Radix.step (by decide) p x)

theorem loaded (p : Program) (x : Nat) {d : Nat} (a : d≤1) :
    entry p (2*x+d)=Radix.block 2 1 d (upper p x) :=
  Radix.splitDigit (w:=2) (by decide) (1::p) a x

theorem forward (p : Program) (x : Nat) {d : Nat} (a : d≤1) :
    high (entry p (2*x+d))=x :=
  congrArg Words.x (Radix.forward p x (m:=1) (by decide) a)

theorem sign (h : Nat) : Radix.sign 2 1 h=(!h.testBit 0) := by
  have u := Radix.low 1 (fun _ => true) h (i:=0) (by decide)
  rw [Gray.bit,show 0+1=1+0 by decide,Radix.shift] at u
  exact (show ∀ a b : Bool, (a ^^ b)=true → a=(!b) by decide) _ _ u

theorem low (p : Program) (x : Nat) {d : Nat} (a : d≤1) :
    let n := entry p (2*x+d)
    n.testBit 0=decide (d=1) ∧ (gray n).testBit 1=false ∧
      bit n=(!(upper p x).testBit 0 ^^ decide (d=1)) := by
  dsimp only
  rw [loaded p x a,bit,Radix.block,Radix.ones,sign]
  have h : d=0 ∨ d=1 := by omega
  rcases h with rfl | rfl <;> cases v : (upper p x).testBit 0 <;>
    simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] <;>
    rw [Radix.data _ _ _ _ (by decide),Radix.data _ _ _ _ (by decide)] <;>
    refine ⟨?_,rfl,rfl⟩
  all_goals
    first | rw [Radix.edge (by decide) (by decide),sign,v];rfl
          | rw [Radix.before (by decide) (by decide),sign,v];rfl

theorem starting (p : Program) (x : Nat) : 0=index (entry p (2*x)) :=
  Radix.down (low p x (d:=0) (by decide)).1

theorem later (p : Program) (x : Nat) : 0≠index (entry p (2*x+1)) := by
  intro h
  have u := Sweep.zero h
  rw [(low p x (d:=1) (by decide)).1] at u;contradiction

theorem immediate (p : Program) (x : Nat) :
    Radix.terminal 2 (entry p (2*x)) 0 ∧ entry p (2*x+1)=entry p (2*x)+1 := by
  have g : Radix.terminal 2 (entry p (2*x)) 0 := by
    exact ⟨⟨Sweep.zero (starting p x),by rw [Radix.withinBlock (by decide)];rfl,
      (low p x (d:=0) (by decide)).2.1⟩,fun _ h => by omega⟩
  obtain ⟨k,b,e⟩ := Radix.step (w:=2) (by decide) (1::p) (2*x)
  rw [Radix.only b g] at e
  exact ⟨g,e.trans (Radix.finish (starting p x))⟩

end Rule30.Rotor.Front.Pair.Compass.Duet
