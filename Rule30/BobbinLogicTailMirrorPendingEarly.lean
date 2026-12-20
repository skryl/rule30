import Rule30.BobbinLogicTailMirrorPendingStop

/-! The unarmed suffix may itself fire first. With at least three
sweeps of clearance it then disables both outstanding signals. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race.Pending
set_option Elab.async false

theorem silenced (j k : Nat) :
    disarmed (send 0 ((timer (j+2) (trigger signalL)++timer (k+2) (trigger event))++signalR)) := by
  have e : send 0 signalR=⟨4,[1,1,1,1,2,4,4,0,4,4,4,0]⟩ := by rfl
  have p : send 0 (timer (j+2) (trigger signalL)++timer (k+2) (trigger event))=
      ⟨0,(timer (j+1) (trigger signalL)).map lift++(timer (k+1) (trigger event)).map lift⟩ := by
    rw [send.append,timer,raised]
    exact congrArg (pre _) (raised (timer (k+1) (trigger event)))
  rw [send.append,p]
  change disarmed (pre _ (send 0 signalR))
  rw [e]
  exact ⟨rfl,Over.join ((safeTimer j _).join (safeTimer k _))
    (show ∀i : Digit,i∈[1,1,1,1,2,4,4,0,4,4,4,0] → Safe 4 i by decide)⟩

theorem before {w : Tape} (h : Over West w) (e : w≠[]) (n m i : Nat)
    (l : delay i+3≤delay n) (r : delay i+3≤delay m) :
    ¬drains (pending w n m (delay i) (trigger signalR)) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le r
  replace hj : delay n=delay i+(j+2+1) := by omega
  replace hk : delay m=delay i+(k+2+1) := by omega
  have t : send 4 (timer (j+2+1) (trigger signalL)++timer (k+2+1) (trigger event))=
      ⟨4,timer (j+2) (trigger signalL)++timer (k+2) (trigger event)⟩ := by
    rw [send.append,timer,peel]
    exact congrArg (pre _) (peel (timer (k+2) (trigger event)))
  have g : send 4
      ((timer (j+2+1) (trigger signalL)++timer (k+2+1) (trigger event))++trigger signalR)=
      ⟨0,(timer (j+2) (trigger signalL)++timer (k+2) (trigger event))++signalR⟩ := by
    rw [send.append,t]
    exact congrArg (pre _) (primary _)
  rw [pending,left,right,hj,hk,timers,timers (delay i) (k+2+1),←join,←join,
      Depth.drop _ (3*(i+1)),arrive h _ _ _ g]
  exact survives h e _ _ (silenced j k)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race.Pending
