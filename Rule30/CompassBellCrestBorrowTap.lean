import Rule30.CompassBellCrestBorrowProgram

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
open HiddenTile
open Buffer (Command margin duration applyAll)

def rank (a : Input) (i : Nat) := 2*3^(a.h-i-1)+up a i+down a i
def slots (a : Input) (i : Nat) := total a.h i+rank a i
def headOps (a : Input) (i : Nat) := past a i++List.replicate (rank a i) Buffer.pass

variable {a : Input} {i : Nat}

theorem aligns (l : i<a.h) : visit a i=18*slots a i+3 := by
  unfold visit begin slots offset rank
  rw [show 3^(a.h-i)=3*3^(a.h-i-1) by
    conv => lhs;rw [show a.h-i=a.h-i-1+1 by omega]
    exact Nat.pow_succ']
  omega

theorem within (a : Input) (i : Nat) : rank a i+1<span a.h i := by
  have u : up a i≤a.m := Nat.div_le_self _ _
  have g : down a i≤a.n := Nat.div_le_self _ _
  have := a.left
  have := a.right
  have := Nat.two_pow_pos i
  have k : 3^(a.h-i-1)≤3^(a.h-i) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold rank span
  omega

theorem headSize (a : Input) (i : Nat) : (headOps a i).length=slots a i := by
  rw [headOps,List.length_append,List.length_replicate,units];rfl

theorem headValue (a : Input) (i : Nat) : applyAll false (headOps a i)=carry a i := by
  rw [headOps,Buffer.append,execute,Buffer.unchanged]

private theorem peel (j k : Nat) (l : j<k) :
    List.replicate k Buffer.pass=List.replicate j Buffer.pass++Buffer.pass::
      List.replicate (k-j-1) Buffer.pass := by
  induction j generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rw [List.replicate_succ];simp
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k => rw [List.replicate_succ,List.replicate_succ (n:=j),List.cons_append,
        ih k (by omega),show k+1-(j+1)=k-j by omega]

theorem expose (l : i<a.h) :
    ∃ rs,plan a=headOps a i++Buffer.pass::rs := by
  obtain ⟨v,p⟩ := split a (show i+1≤a.h from l)
  rw [p,recurrence,peel (rank a i) _ (by have := within a i;omega),headOps]
  simp only [List.append_assoc,List.cons_append]
  exact ⟨_,rfl⟩

theorem generatedHead (l : i<a.h) :
    ∃ rs,plan a=headOps a i++Buffer.pass::rs ∧
      (a.atStep (visit a i)).tape.head?=some
        (run (board a) (830*slots a i+782) (Buffer.siteAt (headOps a i) rs)) := by
  obtain ⟨rs,q⟩ := expose l
  have p := installed a
  rw [show length a.h=(plan a).length from (spanAll a).symm,q] at p
  have e := p.exposed.1
  rw [headValue,Buffer.tickAt,headSize,duration] at e
  exact ⟨rs,q,by rw [e,reads (Nat.le_of_lt l)];cases carry a i <;> rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
