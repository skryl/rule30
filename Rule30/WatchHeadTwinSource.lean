import Rule30.WatchHeadTwinBefore

/-! Each unmarked group of five commands appends one output bit.
Start from two independent bits and undo any number of groups.
The two surviving symbols are always at distinct length-only input
addresses. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin
open Pulse (Word)

def group (b : Bool) : Word := [b,false,false,!b,false]
def earlier (w : Word) := group (w.getLastD false) ++ w.dropLast
def tape : Nat → Key → Word
  | 0,p => input p
  | n+1,p => earlier (tape n p)

theorem length (n : Nat) (p : Key) : (tape n p).length=4*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tape,earlier,group,ih];omega

theorem nonempty (n : Nat) (p : Key) : tape n p≠[] := by
  intro h
  have e := length n p
  rw [h,List.length_nil] at e
  omega

theorem five (b : Bool) (u : Word) :
    iterateSource CTS.next (CTS.initial prog (group b++u)) 5=CTS.initial prog (u++[b]) := by
  cases b <;> simp [iterateSource,CTS.initial,CTS.next,prog,group] <;> decide

theorem shorter (n : Nat) (p : Key) :
    iterateSource CTS.next (CTS.initial prog (tape (n+1) p)) 5=CTS.initial prog (tape n p) := by
  rw [tape,earlier,five,List.getLastD_eq_getLast?,List.getLast?_eq_getLast (nonempty n p),
    Option.getD_some,List.dropLast_concat_getLast]

theorem unmarked (b : Bool) (u : Word) (i : Nat) (h : i<5) :
    ¬goal.marked (iterateSource CTS.next (CTS.initial prog (group b++u)) i) := by
  intro m
  match i with
  | 0 => exact (by decide : (0:Nat)≠2) (congrArg Fin.val m.1)
  | 1 => cases b <;> exact (by decide : (1:Nat)≠2) (congrArg Fin.val m.1)
  | 2 => cases b <;> exact (by decide : some false≠some true) m.2
  | 3 => cases b <;> exact (by decide : (3:Nat)≠2) (congrArg Fin.val m.1)
  | 4 => cases b <;> exact (by decide : (4:Nat)≠2) (congrArg Fin.val m.1)
  | _+5 => omega

def state (k : Nat) (p : Key) :=
  if k%5=0 then CTS.initial prog (tape (k/5) p)
  else iterateSource CTS.next (CTS.initial prog (tape (k/5+1) p)) (5-k%5)

theorem ready (n : Nat) (p : Key) : state (5*n) p=CTS.initial prog (tape n p) := by
  rw [state,if_pos (by omega),show 5*n/5=n by omega]

theorem nextAt (k : Nat) (s : CTS.Config prog) :
    iterateSource CTS.next s (k+1)=CTS.next (iterateSource CTS.next s k) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih _

theorem moves (k : Nat) (p : Key) :
    ¬goal.marked (state (k+1) p) ∧ CTS.next (state (k+1) p)=state k p := by
  rw [state,state]
  by_cases u : (k+1)%5=0
  · rw [if_pos u,if_neg (by omega),show (k+1)/5=k/5+1 by omega,show 5-k%5=1 by omega]
    exact ⟨unmarked _ _ 0 (by decide),rfl⟩
  rw [if_neg u,show (k+1)/5=k/5 by omega,←nextAt]
  refine ⟨unmarked _ _ _ (by omega),?_⟩
  split
  · rw [show 5-(k+1)%5+1=5 by omega,shorter]
  rw [show 5-(k+1)%5+1=5-k%5 by omega]

theorem prefixRun (n : Nat) (p : Key) (j : Nat) (h : j≤5*n) :
    iterateSource CTS.next (CTS.initial prog (tape n p)) j=state (5*n-j) p := by
  induction j with
  | zero => exact (ready n p).symm
  | succ j ih =>
    rw [nextAt,ih (by omega),show 5*n-j=5*n-(j+1)+1 by omega,(moves _ _).2]

def index : Nat → Nat → Nat
  | 0,i => i
  | n+1,i => if index n i=4*n+1 then 0 else index n i+5

theorem literal (n : Nat) (p : Key) (i : Nat) (l : i<2) :
    (tape n p)[index n i]?=(input p)[i]? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : index n i<(tape n p).length := by
      rw [List.getElem?_eq_getElem (by change i<2;omega : i<(input p).length)] at ih
      exact (List.getElem?_eq_some_iff.mp ih).choose
    rw [length] at h
    rw [tape,earlier,index]
    split
    · rename_i e
      rw [e] at ih
      rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,length,
        show 4*n+2-1=4*n+1 by omega,ih]
      match i with
      | 0 => rfl
      | 1 => rfl
      | _+2 => omega
    rw [List.getElem?_append_right (by change 5≤_;omega),
      show index n i+5-(group ((tape n p).getLastD false)).length=index n i by
        simp [group],List.getElem?_dropLast,if_pos (by rw [length];omega)]
    exact ih

def read (w : Word) : Key :=
  (w[index (w.length/4) 0]?.getD false,w[index (w.length/4) 1]?.getD false)

theorem copied (n : Nat) (p : Key) : read (tape n p)=p := by
  rw [read,length,show (4*n+2)/4=n by omega,literal _ _ 0 (by decide),literal _ _ 1 (by decide)]
  rfl

theorem distinct (n : Nat) : index n 0≠index n 1 := by
  intro h
  have e := literal n (false,true) 0 (by decide)
  rw [h,literal _ _ 1 (by decide)] at e
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin
