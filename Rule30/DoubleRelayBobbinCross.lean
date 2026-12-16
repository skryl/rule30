import Rule30.DoubleRelayBobbinEight

/-! Two independent unary registers in an eight-phase cyclic tag table.
A four-bit record shifts the active half of the program. Padding it to
eight bits instead applies the same operation to the entire register.
The roles change at every generation. -/
namespace Rule30.DoubleRelay.Bobbin.Cross
open ForwardLoom.Bobbin (copies)
open HiddenTile.Ivy.Fifo (Word)
open Code (emit shift)
set_option Elab.async false

abbrev X := Eight.P
abbrev Y := Eight.W
abbrev A := Eight.U
def B : Word := [false,false,false,true,false,false,false,false]

structure Control where
  x : Nat
  y : Nat

def scale (c : Nat) (p : Bool) := if p then c else 1
def rotate (p : Bool) (n : Nat) := p ^^ decide (n%2=1)
def expand (p : Bool) (n : Nat) := (5*n+p.toNat)/2
def slot (p : Bool) : Fin 8 := if p then 4 else 0

def program (c : Control) : CTS.Program := ⟨8,by decide,fun j =>
  match j.val with
  | 0 => A
  | 1 => copies B 2
  | 2 => copies X 3
  | 3 => Y
  | 4 => copies A c.x
  | 5 => copies B 3
  | 6 => copies X 2
  | _ => copies Y c.y⟩

def atPhase (c : Control) (p : Bool) (w : Word) : CTS.Config (program c) :=
  ⟨slot p,w⟩

def send (c : Control) (p : Bool) (w : Word) := emit (p:=program c) (slot p) w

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

theorem move (c : Control) (p : Bool) (n : Nat) :
    shift (p:=program c) (slot p) (4*n)=slot (rotate p n) := by
  apply Fin.ext
  change ((slot p).val+4*n)%8=(slot (rotate p n)).val
  cases p <;> by_cases h : n%2=1 <;> simp [rotate,h,slot] <;> omega

private theorem steady (c : Control) (p : Bool) (w v : Word) (r n : Nat)
    (l : w.length=8) (e : send c p w=copies v r) :
    send c p (copies w n)=copies v (r*n) := by
  rw [send,Eight.emit.repeatWord (p:=program c) (slot p) w (by rw [l];exact same c p 1),
    ←send,e,multiply]

private theorem alternate (c : Control) (w v : Word) (q : Bool)
    (l : w.length=4) (e : ∀p,send c p w=copies v (2+(p ^^ q).toNat))
    (p : Bool) (n : Nat) :
    send c p (copies w n)=copies v (expand (p ^^ q) n) := by
  induction n generalizing p with
  | zero => cases p <;> cases q <;> rfl
  | succ n ih =>
    have m : shift (p:=program c) (slot p) w.length=slot (!p) := by
      rw [l];cases p <;> exact move c _ 1
    rw [copies,send,Eight.emit.append,m,←send,←send,e,ih,←join]
    congr 1
    cases p <;> cases q <;> simp [expand] <;> omega

theorem onX (c : Control) (p : Bool) (n : Nat) :
    send c p (copies X n)=copies A (scale c.x p*n) := by
  apply steady _ _ _ _ _ _ rfl
  cases p
  · rfl
  change copies A c.x++[]=_
  rw [List.append_nil];rfl

theorem onB (c : Control) (p : Bool) (n : Nat) :
    send c p (copies B n)=copies Y (scale c.y p*n) := by
  apply steady _ _ _ _ _ _ rfl
  cases p
  · rfl
  change copies Y c.y++[]=_
  rw [List.append_nil];rfl

theorem onY (c : Control) (p : Bool) (n : Nat) :
    send c p (copies Y n)=copies B (expand p n) := by
  have e := alternate c Y B false rfl (by intro b;cases b <;> rfl) p n
  simpa using e

theorem onA (c : Control) (p : Bool) (n : Nat) :
    send c p (copies A n)=copies X (expand (!p) n) := by
  have e := alternate c A X true rfl (by intro b;cases b <;> rfl) p n
  simpa using e

end Rule30.DoubleRelay.Bobbin.Cross
