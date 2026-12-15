import Rule30.CompassBellApertureSevenSoundPortStrideCode

/-! A four-phase source. The ordinary traversal writes a fresh 10
on every lap. The two supported families part at the first generated
read on the shorter tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool

inductive Q where
  | a | b | c | d
  deriving DecidableEq, Repr

def program : CTS.Program :=
  ⟨4,by decide,fun i=>if i.val=2 then [] else [true,false]⟩

def tag : Q → Fin program.size
  | .a => ⟨0,by decide⟩
  | .b => ⟨1,by decide⟩
  | .c => ⟨2,by decide⟩
  | .d => ⟨3,by decide⟩

def stack : Nat → List Bool
  | 0 => []
  | k+1 => true::false::stack k

def input (r : Nat) (a : Bool) := stack (2*r) ++ if a then [false] else []
def start (r : Nat) (a : Bool) := CTS.initial program (input r a)

theorem stackMore (i : Nat) : stack i ++ [true,false]=stack (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [stack,List.cons_append,List.cons_append,ih];rfl

theorem stackSize (i : Nat) : (stack i).length=2*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [stack,List.length_cons,List.length_cons,ih];omega

theorem inputSize (r : Nat) (a : Bool) : (input r a).length=4*r+a.toNat := by
  cases a <;> simp [input,stackSize] <;> omega

/-- i counts complete eastward moves. For an approaching packet,
k is the number of remaining four-command laps. On the other branch,
k counts moves still to the transition to repeated generated 10. -/
def tape : Q → Nat → Nat → Bool → List Bool
  | .a,_,k,false => stack k
  | .b,_,k,false => false::stack k
  | .c,_,k,false => stack k
  | .d,_,k,false => false::stack (k-1)
  | .a,i,k,true => stack (2*k) ++ false::stack i
  | .b,i,0,true => stack i
  | .b,i,k+1,true => false::(stack (2*k+1) ++ false::stack (i+1))
  | .c,i,0,true => false::stack i
  | .c,i,k+1,true => stack (2*k+1) ++ false::stack (i+1)
  | .d,i,0,true => stack i
  | .d,i,k+1,true => false::(stack (2*k) ++ false::stack (i+1))

def state (q : Q) (i k : Nat) (a : Bool) : CTS.Config program := ⟨tag q,tape q i k a⟩

theorem entry (r : Nat) (a : Bool) :
    start r a=state .a 0 (if a then r else 2*r) a := by
  cases a
  · simp [start,input,state,tape,CTS.initial];rfl
  rfl

theorem push (i k : Nat) (a : Bool) :
    CTS.next (state .a i (k+1) a)=state .b i (k+1) a := by
  cases a
  · simp only [state,tape,stack,CTS.next]
    rw [if_pos trivial,show program.rules (tag .a)=[true,false] from rfl,List.cons_append,stackMore,stack]
    rfl
  simp only [state,tape,show 2*(k+1)=2*k+1+1 by omega,stack,List.cons_append,
    CTS.next]
  change CTS.Config.mk _ (false::((stack (2*k+1) ++ false::stack i) ++ [true,false])) = _
  rw [List.append_assoc,List.cons_append,stackMore]
  rfl

theorem shift (i k : Nat) (a : Bool) :
    CTS.next (state .b i (k+1) a)=state .c i (k+1) a := by
  cases a <;> rfl

theorem skip (i k : Nat) (a : Bool) :
    CTS.next (state .c i (k+1) a)=state .d i (k+1) a := by
  cases a <;> simp only [state,tape,stack,List.cons_append,CTS.next]
  all_goals
    rw [if_pos trivial,show program.rules (tag .c)=[] from rfl,List.append_nil]
    rfl

theorem consume (i k : Nat) (a : Bool) :
    CTS.next (state .d i (k+1) a)=state .a (i+1) k a := by
  cases a <;> simp only [state,tape,CTS.next,Nat.add_sub_cancel] <;> rfl

theorem liveA (i : Nat) : CTS.next (state .a i 0 true)=state .b i 0 true := rfl

theorem liveB (i : Nat) : CTS.next (state .b (i+1) 0 true)=state .c (i+1) 0 true := by
  simp only [state,tape,stack,CTS.next]
  change CTS.Config.mk _ (false::stack i ++ [true,false]) = _
  rw [List.cons_append,stackMore,stack]
  rfl

theorem liveC (i : Nat) : CTS.next (state .c i 0 true)=state .d i 0 true := rfl

theorem liveD (i : Nat) : CTS.next (state .d (i+1) 0 true)=state .a (i+1) 0 true := by
  simp only [state,tape,stack,CTS.next]
  change CTS.Config.mk _ (false::stack i ++ [true,false]) = _
  rw [List.cons_append,stackMore,stack]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
