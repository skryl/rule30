import Rule30.CompassTrimBound

/-!
A four-letter substitution erases one level of structure per
pass. The substitution and the input encoder are homomorphisms
on color words. Neither uses a simulated trajectory.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trim

open Triad
open Plan (Target)

def exampleTable : Target where
  prog := ⟨3,by decide,fun i =>
    if i.val=0 then [false] else if i.val=1 then [true,false,false] else []⟩
  mark := ⟨2,by decide⟩
  width := 3
  expands := by decide
  fits := by
    intro i
    dsimp
    split
    · decide
    split <;> decide

def exampleCode := table exampleTable rfl

def block (a : P) : Word :=
  if a=0 then [1,0,0,0] else if a=1 then [0,1,0,0] else [0,0,1,0]

def letter (a : P) : List Bool :=
  if a=0 then [true,false,false] else if a=1 then [false,true,false] else [false,false,true]

def lift (w : Word) := w.flatMap block
def input (w : Word) := w.flatMap letter

theorem wordOf (a : P) : encode 0 (letter a)=(0,[a]) := by decide +revert +kernel

theorem loaded (w : Word) : encode 0 (input w)=(0,w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change encode 0 (letter a++input w)=_
    rw [joinedAt,wordOf]
    simp only [ih,List.singleton_append]

theorem install (w : Word) :
    view exampleTable rfl (exampleTable.start (input w))=(0,w) := by
  rw [view,Target.start]
  simp only [Plan.erase_pack]
  exact loaded w

theorem width (a : P) :
    (block a).length=4 ∧ (letter a).length=3 ∧ (1:P)∈block a ∧ (2:P)∉block a := by
  decide +revert +kernel

theorem liftFacts (w : Word) :
    (lift w).length=4*w.length ∧ (input w).length=3*w.length ∧ Clear (lift w) := by
  induction w with
  | nil => exact ⟨rfl,rfl,blank⟩
  | cons a w ih =>
    change (block a++lift w).length=_ ∧ (letter a++input w).length=_ ∧
      Clear (block a++lift w)
    obtain ⟨y,h,_,g⟩ := width a
    rw [List.length_append,List.length_append,joined,y,h,ih.1,ih.2.1,List.length_cons]
    exact ⟨by omega,by omega,g,ih.2.2⟩

theorem oneBlock (p a : P) :
    finish exampleCode p (block a)=p ∧ out exampleCode p (block a)=[p+a] := by
  decide +revert +kernel

theorem raises (p : P) (w : Word) :
    finish exampleCode p (lift w)=p ∧ out exampleCode p (lift w)=w.map (p+·) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    change finish _ _ (block a++lift w)=_ ∧ out _ _ (block a++lift w)=_
    rw [finishJoin,outJoin,(oneBlock p a).1,(oneBlock p a).2,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem lowers (w : Word) : Triad.step exampleCode (0,lift w)=(0,w) := by
  simp [Triad.step,(raises 0 w).1,(raises 0 w).2,zeroAdd]

end Rule30.Rotor.Front.Pair.Compass.Trim
