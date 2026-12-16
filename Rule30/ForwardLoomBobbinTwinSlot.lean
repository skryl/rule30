import Rule30.ForwardLoomBobbinTwin

/-! Each regenerated bit controls a specific Bobbin write, at a command determined independently of the values of every stored bit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Twin
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
set_option maxHeartbeats 1600000

/-- Command at the first differing record of pair i during sweep j.
Each cycle has three sweeps and uses only the size n, not the data. -/
def slot (n m i j : Nat) := date n m+j*size m n+size m i+5*m

theorem cursor (n m i j : Nat) : slot n m i j%5=4 := by
  have := aligned n m
  rw [slot,sizeFive,sizeFive,Nat.mul_left_comm j]
  omega

def record (j : Nat) : Word := if j=0 then X else if j=1 then P else Z
def offsetAt (j : Nat) := if j=0 then 1 else if j=1 then 0 else 3
def appendAt (j : Nat) := if j=0 then P else if j=1 then Z else X
def stepAt (n m i j : Nat) := slot n m i j+offsetAt j

theorem length (j : Nat) : (record j).length=5 := by
  unfold record;split
  · rfl
  split <;> rfl

theorem layer (u : Word) (m j : Nat) (l : j<3) :
    line source (input u) (date u.length m+j*size m u.length)=tape m (record j) u := by
  rw [←schedule]
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · simpa only [Nat.zero_mul,Nat.add_zero] using first u m
  · simpa only [Nat.one_mul] using second u m
  rw [Nat.two_mul,←Nat.add_assoc]
  exact third u m

theorem atSlot (a v : Word) (b : Bool) (m j : Nat) (l : j<3) :
    let u := a++b::v
    ∃rest,line source (input u) (slot u.length m a.length j)=
      (if b then record j else Y)++rest := by
  let u := a++b::v
  let t := date u.length m+j*size m u.length
  let pre := tape m (record j) a++copies Y m
  have q : line source (input u) t=
      pre++((if b then record j++Y else Y++record j)++tape m (record j) v) := by
    rw [show t=date u.length m+j*size m u.length from rfl,layer u _ _ l]
    change tape m (record j) (a++b::v)=_
    rw [join]
    simp only [tape,List.flatMap_cons,chunk,pre,List.append_assoc]
  have r := sweep q
  have w : pre.length=size m a.length+5*m := by
    rw [List.length_append,count (length _),copies.length];rfl
  rw [w,←Nat.add_assoc] at r
  change ∃rest,line source (input u) (t+size m a.length+5*m)=_++rest
  rw [r]
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,List.append_assoc] <;> exact ⟨_,rfl⟩

theorem selected (a v : Word) (b : Bool) (m j : Nat) (l : j<3) :
    let u := a++b::v
    let k := stepAt u.length m a.length j
    (∃tail,line source (input u) k=b::tail) ∧ table source k=appendAt j := by
  let u := a++b::v
  let k := slot u.length m a.length j
  obtain ⟨rest,e⟩ := atSlot a v b m j l
  have o : offsetAt j<(if b then record j else Y).length := by
    rw [apply_ite List.length,length,show Y.length=5 by rfl,ite_self]
    unfold offsetAt;split
    · decide
    split <;> decide
  obtain ⟨h,f⟩ := offset _ _ _ _ _ e o
  have p : (if b then record j else Y)[offsetAt j]?.getD false=b := by
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> cases b <;> rfl
  change (∃tail,line source (input u) (k+offsetAt j)=b::tail) ∧
    table source (k+offsetAt j)=appendAt j
  constructor
  · rw [p] at f
    change line source (input u) (k+offsetAt j)≠[] at h
    change tip (line source (input u) (k+offsetAt j))=b at f
    cases z : line source (input u) (k+offsetAt j) with
    | nil => contradiction
    | cons x xs => rw [z] at f;exact ⟨xs,by rw [←f];rfl⟩
  have c : k%5=4 := cursor _ _ _ _
  change [P,Y,X,[false],Z][(k+offsetAt j)%5]! = _
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · rw [show (k+offsetAt 0)%5=0 by unfold offsetAt;simp;omega];rfl
  · rw [show (k+offsetAt 1)%5=4 by unfold offsetAt;simp;omega];rfl
  rw [show (k+offsetAt 2)%5=2 by unfold offsetAt;simp;omega];rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Twin
