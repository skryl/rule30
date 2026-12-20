import Rule30.BobbinLogicTailMirrorPendingLaunch

/-! A missed coincidence suppresses both the late signal and the
additional suffix timer, however long its remaining countdown is. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race.Pending
set_option Elab.async false

theorem disarmMore {u : Tape} (g : disarmed (send 0 u)) (k : Nat) (z : Tape) :
    disarmed (send 0 (u++(timer (k+1) z).map lift)) := by
  have a := safeTimer k z
  rw [send.append,g.1,steady a]
  exact ⟨rfl,g.2.join (closed (.inr rfl) a)⟩

theorem onLeft (j : Nat) :
    disarmed (send 0 (signalL++(timer (3*j+2) (trigger event)).map lift)) := by
  have a := safeTimer (3*j+1) (trigger event)
  rw [send.append,show send 0 signalL=⟨4,[]⟩ by rfl]
  change disarmed (pre [] (send 4 _))
  rw [pre.nil,steady a]
  exact ⟨rfl,closed (.inr rfl) a⟩

theorem onRight (j : Nat) :
    disarmed (send 0 (timer (3*j+2) (trigger signalL)++event)) := by
  rw [send.append,timer,raised]
  have e : send 0 event=⟨4,[1,1,1,1,2,4,0,4,4,4]⟩ := by rfl
  change disarmed (pre _ (send 0 event))
  rw [e]
  refine ⟨rfl,Over.join (safeTimer (3*j) (trigger signalL)) ?_⟩
  exact (show ∀i : Digit,i∈[1,1,1,1,2,4,0,4,4,4] → Safe 4 i by decide)

variable {w : Tape} (h : Over West w) (e : w≠[])
include h e

theorem off {v r : Tape} (n k : Nat) (z : Tape)
    (a : send 4 v=⟨0,r⟩) (g : disarmed (send 0 r)) :
    ¬drains ⟨4,w++(timer (delay n) v++timer (delay n+(k+1+1)) z)⟩ := by
  have s : send 4 (v++timer (k+1+1) z)=⟨0,r++(timer (k+1) z).map lift⟩ := by
    rw [send.append,a]
    exact congrArg (pre _) (raised (timer (k+1) z))
  rw [timers,←join,Depth.drop _ (3*(n+1)),arrive h _ _ _ s]
  exact survives h e _ _ (disarmMore g _ _)

theorem unequal (n m d : Nat) (z : Tape) (l : n≠m) (p : delay (min n m)+2≤d) :
    ¬drains (pending w n m d z) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le p
  replace hk : d=delay (min n m)+(k+1+1) := by omega
  rw [hk]
  rcases Nat.lt_or_gt_of_ne l with u|u
  · rw [Nat.min_eq_left (Nat.le_of_lt u)]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
    have a : delay (n+1+j)=delay n+(3*j+2+1) := by unfold delay;omega
    rw [pending,left,right,a,timers,←join]
    apply off h e n k z _ (onLeft j)
    rw [send.append,primary]
    exact congrArg (pre _) (raised (timer (3*j+2) (trigger event)))
  rw [Nat.min_eq_right (Nat.le_of_lt u)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
  have a : delay (m+1+j)=delay m+(3*j+2+1) := by unfold delay;omega
  rw [pending,left,right,a,timers,←join]
  apply off h e m k z _ (onRight j)
  rw [send.append,timer,peel]
  exact congrArg (pre _) (primary _)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race.Pending
