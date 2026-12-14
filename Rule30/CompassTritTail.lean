import Rule30.CompassTritDigits

/-!
Scanning above the lowest binary position is exactly scanning a
rank divided by two. If the target is positive, the corresponding
prefix complement commutes with this deletion.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Sweep (target)

abbrev step := Sweep.step

def accept (a b c : Bool) := a=true → c=true → b=true
def put (a b c : Bool) (d : Nat) :=
  if a then if b && c then 3*d+2 else d
  else if c then d else 3*d+b.toNat

theorem entry (n : Nat) :
    valid n ↔ accept (n.testBit 0) (n.testBit 1) (n.testBit 2) ∧ valid (n/2) := by
  constructor
  · intro h;exact ⟨h 0,((good n).mp h).2⟩
  rintro ⟨a,b⟩ i
  cases i with
  | zero => exact a
  | succ i =>
    have p := b i
    rw [tail,tail,tail] at p
    exact p

theorem head (n : Nat) : code n=put (n.testBit 0) (n.testBit 1) (n.testBit 2) (code (n/2)) :=
  (split n).trans (digit n)

theorem skip {n : Nat} (h : 0<target n) : target (n/2)+1=target n := by
  obtain ⟨a,b⟩ := Sweep.valid (n/2)
  rw [tail] at a b
  have p := Sweep.minimal (n:=n) (i:=target (n/2)+1) a b
  have e : target (n/2)≤target n-1 := by
    apply Sweep.minimal
    · rw [tail,Nat.sub_add_cancel h,(Sweep.valid n).1]
    rw [tail,show target n-1+2+1=target n+2 by omega,(Sweep.valid n).2]
  omega

theorem down {n : Nat} (h : 0<target n) : step n/2=step (n/2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [tail,Sweep.flip,Sweep.flip,tail,←skip h]
  simp

theorem shift {n : Nat} (h : target n=0) : step n/2=n/2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [tail,tail,Sweep.upper (by omega)]

theorem cut {n : Nat} (a : valid n) (h : target n=0) :
    valid (step n) ∧ code (step n)=code n/3 := by
  obtain ⟨x,z⟩ := (edge n).mp h
  rw [entry,shift h,head (step n),shift h,head n,Sweep.lower (by omega),
    Sweep.upper (by omega),Sweep.upper (by omega),x,z]
  have p := ((good n).mp a).2
  cases n.testBit 1 <;> simp [accept,put,p] <;> omega

end Rule30.Rotor.Front.Pair.Compass.Trit
