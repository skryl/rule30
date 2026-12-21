import Rule30.TrackSpoolSpindlePortalShadeJunctionRestore
import Rule30.GridRevisitClockRailCounterRestartSync

/-!
Normalize the entire initial history before loading a second input.
One extra record after the most recent synchronized block supplies
the correct outgoing carry at all required depths. Only this finite
prefix has to contain repeated MINUS words.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Junction
variable {x s : Tape} {n i j k : Nat} {a b c : Bool}
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
namespace Pad
variable {t r m : Nat} {v : List Op} {w : List Bool}

def repeats (t : Nat) := (t+119)/120+1
def span (t : Nat) := 713*repeats t
def Holds (x : Tape) (n t : Nat) := ∀j<span t,x (n+j)=Race.tail j
def period (t : Nat) := train pulse [] (t/15)++pulse.take (t%15)

theorem atKey (h : drop x n=Race.tail) (l : r<t) :
    state (passes x r) (n+span t)=Race.Lock.key r := by
  let a := (r+119)/120
  have e : drop (passes x r) (n+713*a)=Race.Lock.phase r :=
    Restart.Sync.recover (x:=passes x r) (i:=r) (by rw [RingScan.cancel];exact h)
  let b := repeats t-1-a
  have d : n+span t=n+713*a+713*b+713 := by unfold b a span repeats;omega
  have v := Race.Lock.block e b
  rw [d,along]
  have f := sameCarry (x:=drop (passes x r) (n+713*a+713*b))
    (y:=(Race.Lock.bits r).testBit) v (state (passes x r) (n+713*a+713*b))
  rw [f]
  have g := Race.Lock.sync ⟨r%15,by omega⟩ (state (passes x r) (n+713*a+713*b))
  simpa only [Race.Lock.bits,Race.Lock.key,Nat.mod_mod] using g

theorem key (h : Holds x n t) (l : r<t) :
    state (passes x r) (n+span t)=Race.Lock.key r := by
  let y := Rec.concat x n Race.tail
  have f : ∀j<n+span t,x j=y j := by
    intro j a
    rw [show y j=(if j<n then x j else Race.tail (j-n)) from rfl]
    split
    · rfl
    have g := h (j-n) (by omega)
    rwa [Nat.add_sub_of_le (by omega : n≤j)] at g
  have e (r : Nat) : ∀j<n+span t,passes x r j=passes y r j := by
    induction r with
    | zero => exact f
    | succ r ih => exact same_prefix ih
  rw [RingScan.before (e r)]
  exact atKey (x:=y) (Rec.tail ..) l

theorem nextPeriod (t : Nat) :
    period (t+1)=period t++[Race.Lock.key t] := by
  by_cases z : t%15=14
  · rw [period,period,show (t+1)%15=0 by omega,show (t+1)/15=t/15+1 by omega,
      List.take_zero,List.append_nil,append_train,List.append_assoc,Race.Lock.key,z]
    rfl
  have p : ∀j : Fin 14,pulse.take (j.val+1)=pulse.take j.val++[pulse[j.val]?.getD cold] :=
    by decide +kernel
  rw [period,period,show (t+1)%15=t%15+1 by omega,show (t+1)/15=t/15 by omega,
    List.append_assoc,Race.Lock.key,p ⟨t%15,by omega⟩]

theorem reset (h : Holds x n t) : trace x (n+span t) t=period t := by
  suffices ∀j,j≤t → trace x (n+span t) j=period j from this _ (Nat.le_refl _)
  intro j
  induction j with
  | zero => intro; rfl
  | succ j ih =>
    intro g
    rw [Profile.join,ih (by omega),nextPeriod,trace,key h g,trace]

theorem setup (h : Holds (steps x t) n t) :
    drop x (n+span t)=Repeat.unscan (period t) (drop (steps x t) (n+span t)) := by
  rw [Repeat.before,reset h,Repeat.unpacked]

end Pad
end Junction
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
