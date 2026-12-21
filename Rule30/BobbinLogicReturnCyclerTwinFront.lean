import Rule30.BobbinLogicReturnCyclerTwinCriterion

/-!
Necessary conditions on a returning front control. Normalize at
the cursor immediately after the permanent label. Descendants
need only be compatible prefixes of the next normalized word.
All three control words may still be restored jointly.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Action (act below)
open Turing (push pop)
set_option Elab.async false
set_option maxRecDepth 20000

def profile (c : Control) := (send 4 c.front).ones
def agrees (a b : Tape) := ∃u v : Tape,a++u=b++v

theorem compatible {left : Bool} {o : Op} {r : Digit} {c v : Control}
    (t : Check left o r c v) (e : Legal r) :
    act (profile c) (marker r o).tail=(enter left r o).tail ∧
    agrees (below (profile c) ((marker r o).tail++[4])) (profile v) := by
  have b : marker r o=4::(marker r o).tail := by rw [startMarker];rfl
  have i : enter left r o=4::(enter left r o).tail := by rw [startEnter];rfl
  have h := t.1.1
  rw [b,i,act] at h
  refine ⟨(List.cons.inj h).2,?_⟩
  have p := ((exact e).mp t).2 0 0
  have f : ∀x y : Tape, send 0 x=send 0 y → (send 4 x).ones=(send 4 y).ones := by
    intro x y u
    change Branch.sec x 4=Branch.sec y 4
    rw [Normal.uniform,Normal.uniform y]
    exact congrArg (fun s : State => Normal.move 4 s.ones) u
  have z := f _ _ p
  rw [plan,plan,Action.below.product,b,below,send.append,send.append] at z
  rw [Action.below.append]
  exact ⟨_,_,z⟩

def mode (left : Bool) (r : Digit) :=
  if left then Turing.push false false r else Turing.pop false

def path (left : Bool) (r : Digit) := (marker r (mode left r)).tail
def required (left : Bool) (r : Digit) := (enter left r (mode left r)).tail
def full (left : Bool) (r : Digit) := path left r++[4]

def Lane (left : Bool) (r : Digit) (f g : Tape) :=
  act f (path left r)=required left r ∧ agrees (below f (full left r)) g

theorem necessary {left : Bool} {r : Digit} {c v : Control}
    (t : Check left (mode left r) r c v) (e : Legal r) :
    Lane left r (profile c) (profile v) := compatible t e

theorem neutral (left : Bool) {r : Digit} (e : Legal r) :
    act [0] (path left r)=path left r ∧ below [0] (full left r)=[0] := by
  have h := retained (mode left r) e
  have b : marker r (mode left r)=4::path left r := by
    rw [path,startMarker];rfl
  rw [Drift.Sends,b,act,below] at h
  rw [full,Action.below.append]
  have j : below [0] (path left r)=[2] := h.2
  rw [j]
  exact ⟨(List.cons.inj h.1).2,rfl⟩

theorem strip {left : Bool} {r : Digit} {f g : Tape} (e : Legal r)
    (h : Lane left r (0::f) (0::g)) : Lane left r f g := by
  obtain ⟨j,k⟩ := neutral left e
  obtain ⟨a,x,y,b⟩ := h
  change act ([0]++f) _=_ at a
  change below ([0]++f) _ ++ _=_ at b
  rw [Action.append,j] at a
  have m : act [0] (full left r)=full left r := by
    have t := retained (mode left r) e
    have z : marker r (mode left r)=4::path left r := by rw [path,startMarker];rfl
    rw [Drift.Sends,z,below] at t
    rw [full,Action.extend,j,show below [0] (path left r)=[2] from t.2]
    rfl
  rw [Action.below.product,k,m] at b
  exact ⟨a,x,y,(List.cons.inj b).2⟩

theorem mustStart {left : Bool} {r a : Digit} {f g : Tape} (e : Legal r)
    (h : Lane left r (0::f) (a::g)) : a=0 := by
  obtain ⟨x,y,b⟩ := h.2
  change below ([0]++f) _ ++ _=_ at b
  rw [Action.below.product,(neutral left e).2] at b
  exact (List.cons.inj b).1.symm

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
