import Rule30.DoubleRelayBobbinShiftSerial

/-! The command at slot 1 or 5 is a generated decision. A high
writes one X. A low writes nothing. The later command at slot 3
or 7 emits the next copy of this decision together with an optional
Y. A second high in the marker makes the decision editable by a
single bit change. -/
namespace Rule30.DoubleRelay.Bobbin.Shift.Feedback
open ForwardLoom.Bobbin (copies)
open HiddenTile.Ivy.Fifo (Word line)
open Code (shift emit pass)
set_option Elab.async false

def control : Control :=
  ⟨2,fun _ q => q,fun p _ => p.toNat,fun _ q => q.toNat,fun _ => 2⟩

def token (b : Bool) : Word := [false,b,false,true,false,false,false,false]

def release (b : Bool) := token b ++ copies Y b.toNat

def table : CTS.Program := ⟨8,by decide,fun j =>
  [copies X 3,X,copies Y 2,release false,[],X,copies Y 2,release true][j.val]!⟩

def tail (s : State) := token s.pc ++ copies Y s.y
def tape (s : State) := copies X (prefixCount s) ++ tail s
def cfg (p : Bool) (w : Word) : CTS.Config table := ⟨slot p,w⟩
def init (s : State) := cfg s.pad (tape s)
def produce (p : Bool) := emit (p:=table) (slot p)
def phase (s : State) := low s.x
def act (s : State) := turn control s
def runState (s : State) := state control s
def time (s : State) := clock control s
def arrive (s : State) := visit control s
def mark (s : State) := cfg (phase s) (tail s++copies X (made control s.x))

theorem operation (s : State) :
    act s=⟨(3*s.x+1)/2+s.pc.toNat,2*s.y+s.x%2,low s.x,low s.x⟩ := by
  simp only [act,control,turn,low_eq]
  congr 1
  omega

theorem same (p : Bool) (n : Nat) :
    shift (p:=table) (slot p) (8*n)=slot p := by
  apply Fin.ext;change ((slot p).val+8*n)%8=(slot p).val
  omega

theorem advanceX (s : State) :
    shift (p:=table) (slot s.pad) (4*prefixCount s)=slot (phase s) := by
  apply Fin.ext
  exact congrArg Fin.val (head control s.pad s.x)

theorem left (p : Bool) (n : Nat) : produce p (copies X n)=send control p (copies X n) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [copies,produce,send,Eight.emit.append,Eight.emit.append]
    have a : shift (p:=table) (slot p) X.length=slot (!p) := by
      cases p <;> apply Fin.ext <;> decide
    have b : shift (p:=program control) (slot p) X.length=slot (!p) := by
      cases p <;> apply Fin.ext <;> decide
    rw [a,b,show emit (p:=table) (slot p) X=emit (p:=program control) (slot p) X by
      cases p <;> rfl]
    exact congrArg (_ ++ ·) (ih _)

theorem right (p : Bool) (y : Nat) : produce p (copies Y y)=copies Y (2*y) := by
  rw [produce,Eight.emit.repeatWord (p:=table) (slot p) Y (same p 1),
    show emit (p:=table) (slot p) Y=copies Y 2 by cases p <;> rfl,multiply]

theorem issue (p b : Bool) : produce p (token b)=copies X b.toNat++release p := by
  cases p <;> cases b <;> rfl

theorem finish (s : State) :
    copies X (made control s.x)++produce (phase s) (tail s)=tape (act s) := by
  rw [tail,produce,Eight.emit.append,show (token s.pc).length=8*1 by rfl,same,←produce,
    issue,right,release,tape,act,birth,join X _ (control.putX s.pc (low s.x)),tail]
  simp only [control,turn,List.append_assoc,phase]
  rw [←join Y,Nat.add_comm (low _).toNat]

theorem length (s : State) : (tape s).length=(word s).length := by
  rw [tape,tail,List.length_append,List.length_append,word,rest,List.length_append,
    List.length_append]
  rfl

theorem transition (s : State) : pass (init s)=init (act s) := by
  change (⟨shift (p:=table) (slot s.pad) (tape s).length,
    produce s.pad (tape s)⟩ : CTS.Config table)=_
  rw [length,ticks,show 8+8*s.y=8*(s.y+1) by omega,←Code.add,advanceX,same]
  rw [tape,produce,Eight.emit.append,copies.length,show X.length=4 by rfl,advanceX,
    ←produce,←produce,left,prefixCount,onX,finish]
  rfl

theorem stage (s : State) (k : Nat) :
    iterateSource CTS.next (init s) (time s k)=init (runState s k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : time s (k+1)=time s k+(tape (runState s k)).length := by
      rw [length,ticks,time,advance,visit]
      simp [runState,headTime,Nat.add_assoc]
    rw [h,Code.plus,ih]
    exact (Code.cycle _).trans (transition _)

theorem contact (s : State) :
    iterateSource CTS.next (init s) (headTime s)=mark s := by
  have a := Code.passBy (p:=table) (slot s.pad) (copies X (prefixCount s)) (tail s)
  rw [copies.length,show X.length=4 by rfl,advanceX,←produce,left,prefixCount,onX] at a
  exact a

theorem ready (s : State) (k : Nat) :
    iterateSource CTS.next (init s) (arrive s k)=mark (runState s k) := by
  change iterateSource CTS.next _ (time s k+headTime (runState s k))=_
  rw [Code.plus,stage,contact]

end Rule30.DoubleRelay.Bobbin.Shift.Feedback
