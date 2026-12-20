import Rule30.BobbinLogicTailMirrorRaceProgram

/-! A pending timer can cross an entire coincident instruction. The
outgoing phases 1,1,0,4,3 of that instruction undo just one layer
of the timer. Its inner word is arbitrary. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race.Pending
set_option Elab.async false

def low (d : Digit) := d=0 ∨ d=3
instance (d : Digit) : Decidable (low d) := by unfold low;infer_instance

def a (d : Digit) : Digit := d+2
def b (d : Digit) : Digit := if d=0 then 2 else 1
def c (d : Digit) : Digit := if d=0 then 1 else 2
def f (d : Digit) : Digit := if d=0 then 1 else 0

theorem beginStep (u : Tape) : send 1 (u.flatMap higher)=⟨1,u.map a⟩ := by
  induction u with
  | nil => rfl
  | cons d u ih =>
    have e := (show ∀d,send 1 (higher d)=⟨1,[a d]⟩ by decide +kernel) d
    rw [List.flatMap_cons,List.map_cons,send.append,e]
    exact congrArg (pre [a d]) ih

theorem lowTimer (k : Nat) (z : Tape) : Over low (timer (k+1) z) := by
  intro d e
  obtain ⟨i,_,t⟩ := List.mem_flatMap.mp e
  exact (show ∀i d,d∈higher i → low d by decide +kernel) i d t

theorem pass {v : Tape} (h : Over low v) :
    send 1 (v.map a)=⟨1,v.map b⟩ ∧ send 0 (v.map b)=⟨0,v.map c⟩ ∧
    send 4 (v.map c)=⟨4,v.map f⟩ ∧ send 3 (v.map f)=⟨3,v⟩ := by
  induction v with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons d v ih =>
    obtain ⟨u,s,l,r⟩ := ih (fun i e => h i (List.mem_cons_of_mem _ e))
    rcases h d (List.mem_cons_self ..) with rfl|rfl
    · exact ⟨congrArg (pre [2]) u,congrArg (pre [1]) s,
             congrArg (pre [1]) l,congrArg (pre [0]) r⟩
    exact ⟨congrArg (pre [1]) u,congrArg (pre [2]) s,
           congrArg (pre [0]) l,congrArg (pre [3]) r⟩

def event : Tape := [2,2,2,2,3,3,0,3,2,3,2,0,0,0]
def right (m : Nat) := timer (delay m) (trigger event)
def pending (w : Tape) (n m k : Nat) (z : Tape) :=
  State.mk 4 (w++(left n++right m++timer k z))
def stage0 := signalL++event.map lift
def stage1 : Tape := [1,2,1,2,1,1,2,2,3,3,3,3]
def stage2 : Tape := [3,2,3,2,3,3,2,2]
def stage3 : Tape := [2,3,0,0]
def stage4 : Tape := [3,3,3]

theorem arriveFirst (u : Tape) :
    send 4 (trigger signalL++trigger event++u.flatMap higher)=⟨1,stage0++u.map a⟩ := by
  rw [send.append,send.append,primary]
  have t : pre signalL (send 0 (trigger event))=⟨1,stage0⟩ := congrArg (pre _) (secondary event)
  change pre (pre signalL (send 0 (trigger event))).ones
    (send (pre signalL (send 0 (trigger event))).write (u.flatMap higher))=_
  rw [t]
  exact congrArg (pre _) (beginStep _)

theorem encounter {w : Tape} (h : Over West w) (n k : Nat) (z : Tape) :
    turns (pending w n n (delay n+(k+1)) z) (3*(n+1))=
      ⟨1,memory (n+1) w++(stage0++(timer k z).map a)⟩ := by
  rw [pending,left,right,timers,←join,←join]
  exact arrive h _ _ _ (arriveFirst _)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race.Pending
