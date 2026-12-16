import Rule30.DoubleRelayBobbinTrackHeddleHoldAlarm
import Rule30.Plan.Horizon

/-! A three-command cyclic tag program with a genuine branch in its pop and append schedule. Changing the first symbol of a regenerated pair chooses a different queue for the whole next pass. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
open Hold (Safe field width seed)
open Center.Reverse (word)
open CTS (Config Program)
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {x : Row} {b : Bool}

def program : Program := ⟨3,by decide,fun i =>
  if i.val=1 then [true] else [false,true]⟩
def gate (b : Bool) := CTS.initial program [b,true]
def mid (b : Bool) : Config program :=
  ⟨⟨1,by decide⟩,if b then [true,false,true] else [true]⟩
def last (b : Bool) : Config program :=
  ⟨⟨2,by decide⟩,if b then [false,true,true] else [true]⟩

theorem first (b : Bool) : CTS.next (gate b)=mid b := by cases b <;> rfl
theorem second (b : Bool) : CTS.next (mid b)=last b := by cases b <;> rfl
theorem third (b : Bool) : CTS.next (last b)=gate b := by cases b <;> rfl

def state (b : Bool) (i : Nat) := iterateSource CTS.next (gate b) i
theorem cycle (b : Bool) (n : Nat) : state b (3*n)=gate b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,show 3*n+3=3*n+1+1+1 by omega]
    unfold state at *
    rw [CTS.lastStep,CTS.lastStep,CTS.lastStep,ih,first,second,third]

theorem middle (b : Bool) (n : Nat) : state b (3*n+1)=mid b := by
  rw [state,CTS.lastStep,←state,cycle,first]

theorem endStep (b : Bool) (n : Nat) : state b (3*n+2)=last b := by
  rw [show 3*n+2=3*n+1+1 by omega,state,CTS.lastStep,←state,middle,second]

theorem split (k : Nat) : ∃n,k=3*n ∨ k=3*n+1 ∨ k=3*n+2 :=
  ⟨k/3,by omega⟩

theorem live (b : Bool) (i : Nat) : ¬ CTS.halted (state b i) := by
  obtain ⟨n,rfl|rfl|rfl⟩ := split i
  · rw [cycle]; exact List.cons_ne_nil _ _
  · rw [middle]; cases b <;> exact List.cons_ne_nil _ _
  rw [endStep];cases b <;> exact List.cons_ne_nil _ _

def head (b : Bool) (i : Nat) := (state b i).tape.head?.getD false
def written (b : Bool) (i : Nat) :=
  if head b i then program.rules (state b i).phase else []

theorem writes (b : Bool) (n : Nat) :
    written b (3*n)=(if b then [false,true] else []) ∧
    written b (3*n+1)=[true] ∧
    written b (3*n+2)=(if b then [] else [false,true]) := by
  unfold written head
  rw [cycle,middle,endStep]
  cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem front (b : Bool) (n : Nat) :
    head b (3*n)=b ∧ head b (3*n+1)=true ∧ head b (3*n+2)=(!b) := by
  unfold head
  rw [cycle,middle,endStep]
  cases b <;> exact ⟨rfl,rfl,rfl⟩

/-- Each pass emits exactly the next three heads starting at the current
write frontier. The middle command emits the high in either case, but
the command that writes the pair depends on the generated head. -/
theorem stream (b : Bool) (n : Nat) :
    written b (3*n) ++ written b (3*n+1) ++ written b (3*n+2) =
      [head b (3*n+2),head b (3*(n+1)),head b (3*(n+1)+1)] := by
  obtain ⟨u,v,w⟩ := writes b n
  rw [u,v,w,(front b n).2.2,(front b (n+1)).1,(front b (n+1)).2.1]
  cases b <;> rfl

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
