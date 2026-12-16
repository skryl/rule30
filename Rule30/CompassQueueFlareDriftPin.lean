import Rule30.CompassQueueFlareDriftRead

/-! A single changed cell moves to the right by one in one tick. Its complemented value is now the singleton head. Undo the change there and the whole row rejoins the unassisted live orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

def act (x : Row) (s : Int) (b : Bool) := if b then x else Copy.flip x s

def pair (n : Nat) (b : Bool) := act bare (rail n) b
def received (n : Nat) (b : Bool) := run (pair n b) 1
def returned (n : Nat) (b : Bool) := act (received n b) (rail n+1) b

theorem write (n : Nat) (b : Bool) : pair n b=board n false b := by
  cases b
  · have e := (address n false true).2
    rw [clean] at e
    exact e.symm
  exact (clean n).symm

theorem adjacent (n : Nat) :
    bare (rail n-1)=true ∧ bare (rail n)=true ∧ bare (rail n+1)=true ∧ bare (rail n+2)=false := by
  have e (j : Int) : bare (rail n+j)=bit (63+j) :=
    same (by unfold rail lap;omega)
  rw [Int.sub_eq_add_neg,e,show bare (rail n)=bit 63 by simpa using e 0,e,e]
  decide

theorem cross (n : Nat) :
    received n false=Copy.flip (run bare 1) (rail n+1) := by
  funext j
  obtain ⟨l,m,r,w⟩ := adjacent n
  change Rule30.step (Copy.flip bare (rail n)) j=Copy.flip (Rule30.step bare) (rail n+1) j
  by_cases a : j=rail n-1
  · subst j
    simp only [Rule30.step,Copy.flip,if_neg (show rail n-1≠rail n+1 by omega),
      if_neg (show rail n-1≠rail n by omega),if_neg (show rail n-1-1≠rail n by omega),
      l,localRule,Bool.true_or]
  by_cases b : j=rail n
  · subst j
    simp only [Rule30.step,Copy.flip,if_neg (show rail n≠rail n+1 by omega),
      if_neg (show rail n-1≠rail n by omega),if_neg (show rail n+1≠rail n by omega),
      r,localRule,Bool.or_true]
  by_cases c : j=rail n+1
  · subst j
    simp only [Rule30.step,Copy.flip,if_pos rfl,if_neg (show rail n+1≠rail n by omega),
      if_neg (show rail n+1+1≠rail n by omega),Int.add_sub_cancel,m,r,localRule]
    rfl
  rw [Copy.flip,if_neg c,Rule30.step,Rule30.step,Copy.flip,if_neg (by omega),Copy.flip,
    if_neg b,Copy.flip,if_neg (by omega)]

theorem restored (n : Nat) (b : Bool) : returned n b=run bare 1 := by
  cases b
  · rw [returned,act,if_neg (by decide),cross]
    funext i
    by_cases q : i=rail n+1 <;> simp [Copy.flip,q]
  rfl

theorem payload (n : Nat) (b : Bool) :
    pair n b (rail n)=b ∧ received n b (rail n+1)=(!b) ∧
    view (pair n b) (rail n)=Duet.start false b ∧
    view (received n b) (rail n+1)=Duet.singleton b ∧
    view (returned n b) (rail n+1)=Duet.singleton true := by
  have h : active false b 1 := by
    intro i l
    rw [show i=0 by omega];exact fun e => List.cons_ne_nil _ _ e
  have q := reads n h
  have r := reads n (running 1)
  rw [sample,clean] at r
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [write,literal,if_neg (by omega),if_pos rfl]
  · have u : run bare 1 (rail n+1)=false := by
      rw [Mill.Socket.orbit,same (j:=103) (by unfold rail lap;omega)]
      decide
    cases b
    · rw [cross,Copy.flip,if_pos rfl,u]
    exact u
  · rw [write]
    exact reads n (show active false b 0 from fun _ h => False.elim (by omega))
  · rw [received,write]
    exact q
  rw [restored];exact r

theorem nextPair (n : Nat) (b : Bool) :
    run (returned n b) 285=bare ∧
    view (run (returned n b) 285) (rail (n+1))=Duet.start false true := by
  have v : run (returned n b) 285=bare := by
    rw [restored,←run_add]
    exact periodic 1
  rw [v]
  exact ⟨rfl,(payload (n+1) true).2.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift
