import Rule30.ForwardLoomBobbinDepth

/-! Two independent words compare substitution depths by ordinary
exhaustion. The same test works on X/Y input with a fixed six-record
code for each of the two digits. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Depth
open HiddenTile.Ivy.Fifo (Word line)

theorem drop (s : State) (k : Nat) : drains s ↔ drains (turns s k) := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    rw [←turns.add,Nat.add_comm,turns.add]
    induction k with
    | zero => exact h
    | succ k ih => rw [turns,turn,ih,send.nil]
  rintro ⟨n,h⟩
  exact ⟨k+n,by rw [turns.add];exact h⟩

theorem longRight (j : Nat) : ¬drains (pair 0 (j+1)) := by
  rw [drop _ 1]
  change ¬drains (turn (pair 0 (j+1)))
  rw [leftFirst]
  rintro ⟨n,h⟩
  exact survives _ (allowed _ (large j)) n h

theorem longLeft (i : Nat) : ¬drains (pair (i+2) 0) := by
  rw [drop _ 2,rightFirst]
  rintro ⟨n,h⟩
  exact survives _ (allowed _ (large i)) n h

theorem adjacent : drains (pair 1 0) := ⟨2,rfl⟩
theorem equal : drains (pair 0 0) := ⟨1,rfl⟩

theorem comparison (i j : Nat) : drains (pair i j) ↔ i=j ∨ i=j+1 := by
  by_cases a : i<j
  · obtain ⟨u,e⟩ : ∃u,j=u+1+i := ⟨j-(i+1),by omega⟩
    have b : ¬drains (pair i j) := by
      rw [drop _ i,e,show turns (pair i (u+1+i)) i=pair 0 (u+1) by
        simpa using peelMany 0 (u+1) i]
      exact longRight u
    exact iff_of_false b (by omega)
  by_cases b : j+1<i
  · obtain ⟨u,e⟩ : ∃u,i=u+2+j := ⟨i-(j+2),by omega⟩
    have c : ¬drains (pair i j) := by
      rw [drop _ j,e,show turns (pair (u+2+j) j) j=pair (u+2) 0 by
        simpa using peelMany (u+2) 0 j]
      exact longLeft u
    exact iff_of_false c (by omega)
  refine iff_of_true ?_ (by omega)
  rw [drop _ j]
  rcases (show i=j ∨ i=1+j by omega) with e|e
  · rw [e,show turns (pair j j) j=pair 0 0 by simpa using peelMany 0 0 j]
    exact equal
  rw [e,show turns (pair (1+j) j) j=pair 1 0 by simpa using peelMany 1 0 j]
  exact adjacent

def blocks (w : Word) := w.flatMap (fun b=>if b then B else P)
def record (b : Bool) : Word :=
  if b then [false,true,false,false,false,false] else [false,false,false,true,false,false]
def tags (w : Word) := w.flatMap record
def tail : Word := [false,false,false,false]
def test (w : Word) := load (tags w++tail)

theorem readBlocks (w : Word) : scan 0 (blocks w)=⟨0,digits w⟩ := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [blocks,List.flatMap_cons,←blocks,scan.append]
    have e : (scan 0 (if b then B else P)).write=0 := by cases b <;> rfl
    rw [e,ih]
    cases b <;> rfl

theorem readTags (w : Word) :
    turns (scan 0 (test w)) 2=⟨0,digits w⟩ := by
  rw [test,transduction]
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [tags,List.flatMap_cons,←tags,List.append_assoc,count.append]
    have e : (count 1 (record b)).write=1 := by cases b <;> rfl
    rw [e,ih]
    cases b <;> rfl

def stops (w : Word) := ∃t,line source w t=[]

theorem sameEnd (w : Word) : stops (test w) ↔ stops (blocks w) := by
  rw [stops,stops,halt,halt,readBlocks,drop _ 2,readTags]

theorem raw (i j : Nat) :
    stops (blocks (tree i++tree j)) ↔ i=j ∨ i=j+1 := by
  rw [stops,halt,readBlocks,digits,List.map_append]
  exact comparison i j

theorem records (i j : Nat) :
    stops (test (tree i++tree j)) ↔ i=j ∨ i=j+1 := by
  rw [sameEnd,raw]

theorem eqRaw (i j : Nat) :
    stops (blocks (tree (2*i))++blocks (tree (2*j))) ↔ i=j := by
  rw [blocks,blocks,←List.flatMap_append,←blocks,raw]
  omega

def bitPrefix (i : Nat) := tags (tree (2*i))
def bitSuffix (j : Nat) := tags (tree (2*j))++tail

theorem eqBits (i j : Nat) :
    stops (load (bitPrefix i++bitSuffix j)) ↔ i=j := by
  rw [bitPrefix,bitSuffix,tags,tags,←List.append_assoc,←List.flatMap_append,←tags,
      ←test,records]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Depth
