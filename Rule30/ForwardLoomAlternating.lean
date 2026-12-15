import Rule30.ForwardLoomGuard

/-! The two left roots have equal width. Joint lowering exchanges
their roles on every generation. The tie test is decided by the
surviving left state, even though neither input initially marks. -/
namespace Rule30.ForwardLoom.Alternating
open Rotor.Front.Pair.Compass
open Triad (Word P State Clear marked)
open Trim (exampleCode lift)

def left : Nat → Bool → Word
  | 0,b => if b then [0,1] else [0,0]
  | n+1,b => lift (left n (!b))

def right : Nat → Word
  | 0 => [1,1,1,0,0,0]
  | m+1 => lift (right m)

def state (n m : Nat) (b : Bool) : State := (0,left n b ++ right m)
def tape (n m : Nat) : List Bool :=
  Trim.input (left n false) ++ [false,false,false] ++ Trim.input (right m)

theorem start (n m : Nat) :
    Triad.view Trim.exampleTable rfl (Trim.exampleTable.start (tape n m))=state n m false := by
  rw [Triad.view,Plan.Target.start]
  simp only [Plan.erase_pack]
  change Triad.encode 0 (tape n m)=_
  rw [tape,Triad.joinedAt,Triad.joinedAt,Trim.loaded]
  have z : Triad.encode 0 [false,false,false]=(0,[]) := by decide
  simp only [z,Trim.loaded,List.append_nil]
  rfl

theorem generation (n m i : Nat) :
    Trim.event (tape n m) i ↔
      marked (iterateSource (Triad.step exampleCode) (state n m false) i) := by
  rw [Trim.event,Triad.hits Trim.exampleTable rfl,start]
  rfl

theorem sizes (n m : Nat) (b : Bool) :
    (left n b).length=2*4^n ∧ (right m).length=6*4^m := by
  constructor
  · induction n generalizing b with
    | zero => cases b <;> decide
    | succ n ih =>
      rw [left,(Trim.liftFacts _).1,ih,Nat.pow_succ]
      omega
  induction m with
  | zero => decide
  | succ m ih =>
    rw [right,(Trim.liftFacts _).1,ih,Nat.pow_succ]
    omega

theorem cleanLeft (n : Nat) (b : Bool) : Clear (left n b) := by
  cases n with
  | zero => cases b <;> unfold Clear <;> decide
  | succ n => exact (Trim.liftFacts _).2.2

theorem clean (n m : Nat) (b : Bool) : Clear (state n m b).2 := by
  apply Triad.joined.mpr
  refine ⟨cleanLeft _ _,?_⟩
  cases m with
  | zero => unfold Clear;decide
  | succ m => exact (Trim.liftFacts _).2.2

theorem descend (n m : Nat) (b : Bool) :
    Triad.step exampleCode (state (n+1) (m+1) b)=state n m (!b) := by
  rw [state,left,right,show lift (left n (!b)) ++ lift (right m)=
      lift (left n (!b) ++ right m) by simp only [lift,List.flatMap_append],Trim.lowers]
  rfl

theorem both (m : Nat) : (0:P)∈right m ∧ (1:P)∈right m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [right,lift]
    exact ⟨List.mem_flatMap.mpr ⟨0,ih.1,by decide⟩,
           List.mem_flatMap.mpr ⟨0,ih.1,by decide⟩⟩

theorem oneSide (m : Nat) (b : Bool) : marked (Triad.step exampleCode (state 0 (m+1) b)) := by
  change (2:P)∈Triad.out exampleCode 0 (left 0 b ++ right (m+1))
  rw [Triad.outJoin,right,(Trim.raises ..).2]
  apply List.mem_append_right
  cases b
  · exact List.mem_map.mpr ⟨0,(both m).1,by decide⟩
  exact List.mem_map.mpr ⟨1,(both m).2,by decide⟩

theorem tieOn : marked (Triad.step exampleCode (state 0 0 false)) := by unfold marked;decide

theorem tieOff : Triad.step exampleCode (state 0 0 true)=(1,[1,1,1,1]) ∧
    Triad.step exampleCode (1,[1,1,1,1])=(1,[1,1,1,1]) := by decide

def reach (s : State) := ∃ i, marked (iterateSource (Triad.step exampleCode) s i)

theorem next {s : State} (c : Clear s.2) : reach s ↔ reach (Triad.step exampleCode s) := by
  constructor
  · rintro ⟨i,e⟩
    cases i with
    | zero => exact False.elim (c e)
    | succ i => exact ⟨i,e⟩
  rintro ⟨i,e⟩
  exact ⟨i+1,e⟩

theorem fixed (s : State) (c : Clear s.2) (e : Triad.step exampleCode s=s) : ¬reach s := by
  rintro ⟨i,h⟩
  have p : iterateSource (Triad.step exampleCode) s i=s := by
    clear h
    induction i with
    | zero => rfl
    | succ i ih => rw [iterateSource,e,ih]
  rw [p] at h
  exact c h

theorem alone (n : Nat) (b : Bool) : ¬reach (0,left n b) := by
  rw [next (s:=(0,left n b)) (cleanLeft n b)]
  cases n with
  | zero => cases b <;> apply fixed <;> first | unfold Clear;decide | decide
  | succ n => rw [left,Trim.lowers];exact alone n _

theorem trailing (n : Nat) (b : Bool) : ¬reach (0,left n b ++ [0,0,0]) := by
  have a : Clear (left n b ++ [0,0,0]) :=
    Triad.joined.mpr ⟨cleanLeft n b,by unfold Clear;decide⟩
  rw [next (s:=(0,left n b ++ [0,0,0])) a]
  cases n with
  | zero => cases b <;> apply fixed <;> first | unfold Clear;decide | decide
  | succ n =>
    rw [left,Triad.step]
    dsimp only
    have k := Trim.raises 0 (left n (!b))
    simp [Triad.zeroAdd] at k
    rw [Triad.finishJoin,Triad.outJoin,k.1,k.2,
      show Triad.out exampleCode 0 [0,0,0]=[] by decide,List.append_nil]
    exact alone _ _

theorem blocked (n : Nat) (b : Bool) : ¬reach (state (n+1) 0 b) := by
  rw [next (clean (n+1) 0 b),state,left,Triad.step]
  dsimp only
  have k := Trim.raises 0 (left n (!b))
  simp [Triad.zeroAdd] at k
  rw [Triad.finishJoin,Triad.outJoin,k.1,k.2]
  exact trailing _ _

end Rule30.ForwardLoom.Alternating
