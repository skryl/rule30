import Rule30.CompassQueueSeek

/-!
The comparison to the survivor launch is finite at every trial.
It still uses a previous row, with no constant bound on the width.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Panel
open Pulse (Word)
variable (q : Panel)

def marksAt (j : Nat) : Nat → Row → Nat → Bool
  | 0, _, t => decide (t=0)
  | m+1, x, t => someUpTo t fun a =>
      q.firstAt x (q.clear j) a && marksAt j m (q.after x a) (t-a)

theorem counted (j m : Nat) (x : Row) (t : Nat) :
    q.marksAt j m x t=true ↔ q.Marks j m x t := by
  induction m generalizing t x with
  | zero => simp [Marks,marksAt]
  | succ m ih =>
    simp only [marksAt,Marks,anyBound,Bool.and_eq_true,q.probe,ih]
    constructor
    · rintro ⟨a,u,p,z⟩
      exact ⟨a,t-a,p,by omega,z⟩
    rintro ⟨a,d,p,rfl,z⟩
    exact ⟨a,by omega,p,by rwa [Nat.add_sub_cancel_left]⟩

def extendAt (x : Row) (m t : Nat) : Bool :=
  if m=0 then decide (t=0) else
    someUpTo t fun k => someUpTo t fun a =>
      q.seek (a+1) x k a && someUpTo (t-a) fun e =>
        let y := q.after x a
        q.marksAt (k+1) (m-2) y e &&
          q.firstAt (q.after y e) (fun z => q.matchesAt z x k) (t-a-e)

theorem confirmed (j : Nat) (w : Word) (m t : Nat) :
    q.extendAt (q.deck j w) m t=true ↔ q.Extend (q.deck j w) m t := by
  rw [extendAt,Extend]
  split
  · simp
  simp only [anyBound,Bool.and_eq_true,q.counted,q.probe,q.seekCheck (Nat.lt_succ_self _),Restore]
  constructor
  · rintro ⟨k,_,a,ha,g,e,he,u,v⟩
    exact ⟨k,a,e,t-a-e,g,u,v,by omega⟩
  rintro ⟨k,a,e,r,g,u,v,rfl⟩
  have := q.endBound g
  exact ⟨k,by omega,a,by omega,g,e,by omega,u,by rwa [show a+e+r-a-e=r by omega]⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Panel
