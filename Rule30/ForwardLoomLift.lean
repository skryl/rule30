import Rule30.CompassTrimSeparate

/-!
An unrestricted pair of independently lifted inputs. Three copies
of the right level make its unmatched bottom harmless. The marked
language on the two levels is strict comparison in either order.
-/
namespace Rule30.ForwardLoom.Shutter.Source
open Rotor.Front.Pair.Compass
open Triad (P Word State Clear marked)
open Trim (exampleCode level lift legal)

def side (m : Nat) := level 1 m ++ level 1 m ++ level 1 m

def colors (n m : Nat) := level 0 n ++ side m

def state (n m : Nat) : State := (0,colors n m)

def tape (n m : Nat) : List Bool :=
  Trim.input (level 0 n) ++ [false,false,false] ++ Trim.input (side m)

def reach (q : State) := ∃ t, marked (iterateSource (Triad.step exampleCode) q t)

theorem left_length (n : Nat) : (Trim.input (level 0 n)).length=3*4^n := by
  rw [(Trim.liftFacts _).2.1,Trim.sizeLevel]

theorem right_length (m : Nat) : (Trim.input (side m)).length=9*4^m := by
  rw [(Trim.liftFacts _).2.1,side,List.length_append,List.length_append,Trim.sizeLevel]
  omega

theorem start (n m : Nat) :
    Triad.view Trim.exampleTable rfl (Trim.exampleTable.start (tape n m))=state n m := by
  rw [Triad.view,Plan.Target.start]
  simp only [Plan.erase_pack]
  change Triad.encode 0 (tape n m)=_
  rw [tape,Triad.joinedAt,Triad.joinedAt,Trim.loaded]
  have z : Triad.encode 0 [false,false,false]=(0,[]) := by decide
  simp only [z,Trim.loaded,List.append_nil]
  rfl

theorem generation (n m i : Nat) :
    Trim.event (tape n m) i ↔ marked (iterateSource (Triad.step exampleCode) (state n m) i) := by
  rw [Trim.event,Triad.hits Trim.exampleTable rfl,start]
  rfl

theorem clean (n m : Nat) : Clear (state n m).2 := by
  have b := legal 1 (by decide) m
  exact Triad.joined.mpr ⟨legal 0 (by decide) n,
    Triad.joined.mpr ⟨Triad.joined.mpr ⟨b,b⟩,b⟩⟩

theorem liftSide (m : Nat) : lift (side m)=side (m+1) := by
  simp only [side,level,lift,List.flatMap_append]

theorem descend (n m : Nat) :
    Triad.step exampleCode (state (n+1) (m+1))=state n m := by
  have eq : colors (n+1) (m+1)=lift (colors n m) := by
    rw [colors,level,←liftSide,colors,lift,lift,lift,List.flatMap_append]
  rw [state,eq,Trim.lowers]
  rfl

theorem generated (m : Nat) :
    marked (Triad.step exampleCode (state 0 (m+1))) := by
  change (2:P)∈Triad.out exampleCode 0 (0::side (m+1))
  rw [Triad.out,←liftSide]
  apply List.mem_append_right
  change (2:P)∈Triad.out exampleCode 1 (lift (side m))
  rw [(Trim.raises ..).2,List.mem_map]
  exact ⟨1,List.mem_append_right _ (Trim.present m),rfl⟩

theorem first {n m : Nat} (a : n<m) :
    Trim.event (tape n m) (n+1) ∧ ∀ i≤n, ¬Trim.event (tape n m) i := by
  have h : Triad.First exampleCode (state n m) (n+1) := by
    induction n generalizing m with
    | zero =>
      cases m with
      | zero => omega
      | succ m => exact ⟨clean _ _,generated m⟩
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [Triad.First,descend]
        exact ⟨clean _ _,ih (by omega)⟩
  constructor
  · rw [generation]
    have e := h.before (Nat.le_refl _)
    rw [Nat.sub_self,Triad.First] at e
    exact e
  intro i hi
  rw [generation]
  have e := h.before (by omega : i≤n+1)
  rw [show n+1-i=n-i+1 by omega,Triad.First] at e
  exact e.1

private theorem next {q : State} (h : Clear q.2) :
    reach q ↔ reach (Triad.step exampleCode q) := by
  constructor
  · rintro ⟨i,e⟩
    cases i with
    | zero => exact False.elim (h e)
    | succ i => exact ⟨i,e⟩
  rintro ⟨i,e⟩
  exact ⟨i+1,e⟩

private theorem safe (q : State) (clear : Clear q.2)
    (e : Triad.step exampleCode q=q) : ¬reach q := by
  rintro ⟨t,h⟩
  have eq : iterateSource (Triad.step exampleCode) q t=q := by
    clear h
    induction t with
    | zero => rfl
    | succ t ih => rw [iterateSource,e,ih]
  rw [eq] at h
  exact clear h

private theorem deleted : ¬reach (1,[]) :=
  safe _ Triad.blank (by decide)

private theorem alone (n : Nat) : ¬reach (0,level 0 n) := by
  rw [next (q:=(0,level 0 n)) (legal 0 (by decide) n)]
  cases n with
  | zero => exact deleted
  | succ n => rw [level,Trim.lowers];exact alone n

private theorem raisesZero (w : Word) :
    Triad.finish exampleCode 0 (lift w)=0 ∧ Triad.out exampleCode 0 (lift w)=w := by
  simpa [Triad.zeroAdd] using Trim.raises 0 w

private theorem trailing (n : Nat) : ¬reach (0,level 0 n++[0,0,0]) := by
  have e : Clear (level 0 n++[0,0,0]) :=
    Triad.joined.mpr ⟨legal 0 (by decide) n,by unfold Clear;decide⟩
  rw [next (q:=(0,level 0 n++[0,0,0])) e]
  cases n with
  | zero => exact deleted
  | succ n =>
    rw [level,Triad.step]
    dsimp only
    rw [Triad.finishJoin,Triad.outJoin,(raisesZero _).1,(raisesZero _).2,
      show Triad.out exampleCode 0 [0,0,0]=[] by decide,List.append_nil]
    exact alone n

theorem blocked (n : Nat) : ¬reach (state n 0) := by
  rw [next (q:=state n 0) (clean n 0)]
  cases n with
  | zero =>
    change ¬reach (1,[1,1,1])
    exact safe _ (by unfold Clear;decide) (by decide)
  | succ n =>
    rw [state,colors,level,Triad.step]
    dsimp only
    rw [Triad.finishJoin,Triad.outJoin,(raisesZero _).1,(raisesZero _).2]
    exact trailing n

theorem quiet {n m : Nat} (a : m≤n) : ¬reach (state n m) := by
  induction m generalizing n with
  | zero => exact blocked n
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [next (clean _ _),descend]
      exact ih (by omega)

theorem exact (n m : Nat) : Trim.fires (tape n m) ↔ n<m := by
  rw [Trim.markedIff]
  constructor
  · rintro ⟨i,h⟩
    exact Nat.gt_of_not_le (fun e => quiet e ⟨i,(generation n m i).mp h⟩)
  exact fun a => ⟨_,(first a).1⟩

end Rule30.ForwardLoom.Shutter.Source
