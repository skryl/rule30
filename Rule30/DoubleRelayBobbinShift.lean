import Rule30.DoubleRelayBobbinEightGrow

/-! A looping eight-phase tag program. A one-bit alignment carry in
the number of X records lets the intervening marker read exactly the
low bit of the left register. Its appendant can change both registers
and the control state. -/
namespace Rule30.DoubleRelay.Bobbin.Shift
open ForwardLoom.Bobbin (copies)
open HiddenTile.Ivy.Fifo (Word)
open Code (shift emit pass)
set_option Elab.async false

/-- Each entry determines one fixed cyclic tag table of eight words. -/
structure Control where
  gain : Nat
  jump : Bool → Bool → Bool
  putX : Bool → Bool → Nat
  putY : Bool → Bool → Nat
  scale : Bool → Nat

structure State where
  x : Nat
  y : Nat
  pc : Bool
  pad : Bool
deriving DecidableEq, Repr

def X : Word := [true,false,false,false]
def marker (pc : Bool) : Word := [false,!pc,false,pc,false,false,false,false]
def Y : Word := [false,false,true,false,false,false,false,false]
def low (x : Nat) := decide (x%2=1)
def slot (p : Bool) : Fin 8 := if p then 4 else 0

def record (c : Control) (pc q : Bool) :=
  copies X (c.putX pc q) ++ marker (c.jump pc q) ++ copies Y (c.putY pc q)

def program (c : Control) : CTS.Program := ⟨8,by decide,fun j =>
  match j.val with
  | 0 => copies X (c.gain+1)
  | 1 => record c false false
  | 2 => copies Y (c.scale false)
  | 3 => record c true false
  | 4 => []
  | 5 => record c false true
  | 6 => copies Y (c.scale true)
  | _ => record c true true⟩

def prefixCount (s : State) := s.x+s.pad.toNat
def rest (s : State) := marker s.pc ++ copies Y s.y
def word (s : State) := copies X (prefixCount s) ++ rest s
def atPhase (c : Control) (p : Bool) (w : Word) : CTS.Config (program c) := ⟨slot p,w⟩
def start (c : Control) (s : State) := atPhase c s.pad (word s)
def send (c : Control) (p : Bool) := emit (p:=program c) (slot p)

def turn (c : Control) (s : State) : State :=
  let q := low s.x
  ⟨(c.gain+1)*(s.x/2)+c.gain*(s.x%2)+c.putX s.pc q,
   c.scale q*s.y+c.putY s.pc q,c.jump s.pc q,q⟩

def made (c : Control) (x : Nat) := (c.gain+1)*(x/2+x%2)

theorem join (w : Word) (m n : Nat) : copies w (m+n)=copies w m++copies w n := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [Nat.succ_add,copies,ih,copies,List.append_assoc]

theorem multiply (w : Word) (m n : Nat) : copies (copies w m) n=copies w (m*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,ih,Nat.mul_succ,Nat.add_comm,join]

theorem same (c : Control) (p : Bool) (n : Nat) :
    shift (p:=program c) (slot p) (8*n)=slot p := by
  apply Fin.ext
  change ((slot p).val+8*n)%8=(slot p).val
  omega

theorem head (c : Control) (p : Bool) (x : Nat) :
    shift (p:=program c) (slot p) (4*(x+p.toNat))=slot (low x) := by
  apply Fin.ext
  change ((slot p).val+4*(x+p.toNat))%8=(slot (low x)).val
  cases p <;> by_cases v : x%2=1 <;> simp [slot,low,v] <;> omega

theorem pad (c : Control) (x : Nat) :
    send c true (copies X (x+1))=send c false (copies X x) := by
  rw [copies,send,Eight.emit.append]
  have a : shift (p:=program c) (slot true) X.length=slot false := by
    apply Fin.ext;change (4+4)%8=0;decide
  rw [a]
  rfl

theorem oneX (c : Control) : send c false X=copies X (c.gain+1) := by
  change copies X (c.gain+1)++[]=_
  rw [List.append_nil]

theorem onX (c : Control) (p : Bool) (x : Nat) :
    send c p (copies X (x+p.toNat))=copies X (made c x) := by
  have u : send c false (copies X x)=copies X (made c x) := by
    induction x using Nat.strongRecOn with
    | ind x ih =>
      cases x with
      | zero => simp [copies,made,send,emit]
      | succ x =>
        rw [copies,send,Eight.emit.append,←send,oneX]
        cases x with
        | zero => simp [emit,copies,made]
        | succ x =>
          change copies X (c.gain+1)++send c true (copies X (x+1))=_
          rw [pad,ih x (by omega),←join,made,made,
            show (x+1+1)/2+(x+1+1)%2=x/2+x%2+1 by omega,Nat.mul_succ,Nat.add_comm]
  cases p
  · exact u
  exact (pad c _).trans u

theorem onY (c : Control) (p : Bool) (y : Nat) :
    send c p (copies Y y)=copies Y (c.scale p*y) := by
  have one : send c p Y=copies Y (c.scale p) := by
    cases p
    · change copies Y (c.scale false)++[]=_
      rw [List.append_nil]
    change copies Y (c.scale true)++[]=_
    rw [List.append_nil]
  rw [send,Eight.emit.repeatWord (p:=program c) (slot p) Y (same c p 1),←send,one,multiply]

theorem onMarker (c : Control) (p pc : Bool) :
    send c p (marker pc)=record c pc p := by
  cases p <;> cases pc
  · change record c false false++[]=_;rw [List.append_nil]
  · change record c true false++[]=_;rw [List.append_nil]
  · change record c false true++[]=_;rw [List.append_nil]
  · change record c true true++[]=_;rw [List.append_nil]

theorem onRest (c : Control) (p : Bool) (s : State) :
    send c p (rest s)=record c s.pc p++copies Y (c.scale p*s.y) := by
  rw [rest,send,Eight.emit.append,show (marker s.pc).length=8*1 by rfl,same c p 1,←send,onMarker,onY]

theorem birth (c : Control) (s : State) :
    prefixCount (turn c s)=made c s.x+c.putX s.pc (low s.x) := by
  have u : (low s.x).toNat=s.x%2 := by
    by_cases e : s.x%2=1 <;> simp [low,e] <;> omega
  simp only [prefixCount,turn,made,u,Nat.mul_add,Nat.add_mul,Nat.one_mul]
  omega

theorem collect (c : Control) (s : State) :
    copies X (made c s.x)++(record c s.pc (low s.x)++copies Y (c.scale (low s.x)*s.y))=
      word (turn c s) := by
  rw [word,birth,join,rest,record]
  simp only [turn,List.append_assoc]
  rw [←join Y,Nat.add_comm (c.putY _ _)]

theorem ticks (s : State) : (word s).length=4*prefixCount s+(8+8*s.y) := by
  rw [word,rest,List.length_append,List.length_append,copies.length,copies.length]
  rfl

theorem step (c : Control) (s : State) : pass (start c s)=start c (turn c s) := by
  change (⟨shift (p:=program c) (slot s.pad) (word s).length,
    send c s.pad (word s)⟩ : CTS.Config (program c))=_
  rw [ticks,show 8+8*s.y=8*(s.y+1) by omega,←Code.add,prefixCount,head,same]
  rw [word,send,Eight.emit.append,copies.length,show X.length=4 by rfl,prefixCount,
    head,←send,←send,onX,onRest,collect]
  rfl

end Rule30.DoubleRelay.Bobbin.Shift
