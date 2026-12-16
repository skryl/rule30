import Rule30.DoubleRelayBobbinCodeRun

/-! A direct three-generation arithmetic loop for an eight-phase cyclic tag
program. All phase information is held by the head and the length of the
actual binary queue. The table stays fixed throughout every pass. -/
namespace Rule30.DoubleRelay.Bobbin.Eight
open ForwardLoom.Bobbin (copies)
open HiddenTile.Ivy.Fifo (Word line config)
open Code (shift emit pass cycle plus)
set_option Elab.async false

structure Table where
  a : Nat
  b : Nat
  c : Nat

def P : Word := [true,false,false,false,false,false,false,false]
def W : Word := [false,true,false,false]
def U : Word := [false,false,true,false]
def V : Word := [false,false,false,true]

def input (n : Nat) := copies P n
def program (s : Table) : CTS.Program :=
  ⟨8,by decide,fun j => match j.val with
    | 0 => W
    | 1 => U
    | 2 => input s.a
    | 3 => input s.c
    | 5 => V
    | 6 => input s.b
    | _ => []⟩

def state (s : Table) (i : Fin 8) (w : Word) : CTS.Config (program s) := ⟨i,w⟩
def start (s : Table) (n : Nat) := state s 0 (input n)
def queue (s : Table) (n k : Nat) := line (program s) (input n) k
def phase (n : Nat) : Fin 8 := if n%2=0 then 0 else 4
def choice (n : Nat) : Word := copies (U++V) (n/2) ++ (if n%2=0 then [] else U)

def next (s : Table) (n : Nat) :=
  if n%2=0 then s.a*(n/2) else (s.b+s.c)*(n/2)+s.b

theorem input.length (n : Nat) : (input n).length=8*n := by
  rw [input,copies.length];rfl

theorem input.empty (n : Nat) : input n=[] ↔ n=0 := by
  rw [←List.length_eq_zero_iff,input.length];omega

theorem choice.length (n : Nat) : (choice n).length=4*n := by
  rw [choice,List.length_append,copies.length]
  split <;> simp only [U,V,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem input.append (m n : Nat) : input (m+n)=input m++input n := by
  unfold input
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [Nat.succ_add,copies,ih,copies,List.append_assoc]

theorem repeatWord (m n : Nat) : copies (input m) n=input (m*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,ih,Nat.mul_succ,Nat.add_comm,input.append]

theorem emit.append {p : CTS.Program} (i : Code.Position p) (x y : Word) :
    emit i (x++y)=emit i x++emit (shift i x.length) y := by
  induction x generalizing i with
  | nil => rw [List.length_nil,Code.zero,emit,List.nil_append,List.nil_append]
  | cons b x ih => rw [List.cons_append,emit,emit,ih,Code.wrap,List.append_assoc]

theorem emit.repeatWord {p : CTS.Program} (i : Code.Position p) (w : Word)
    (h : shift i w.length=i) (n : Nat) :
    emit i (copies w n)=copies (emit i w) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,emit.append,h,ih,copies]

private theorem pair (w : Word) (n : Nat) : copies w (2*n)=copies (w++w) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,copies,copies,ih,copies,List.append_assoc]

private theorem ptr (s : Table) (i : Fin 8) (n : Nat) :
    shift (p:=program s) i (8*n)=i := by
  apply Fin.ext
  change (i.val+8*n)%8=i.val
  omega

theorem first (s : Table) (n : Nat) :
    pass (start s n)=state s 0 (copies W n) := by
  change state s (shift (p:=program s) (0:Fin 8) (input n).length)
    (emit (p:=program s) (0:Fin 8) (input n))=_
  rw [input.length,ptr,input,emit.repeatWord (p:=program s) (0:Fin 8) P (ptr s 0 1)]
  rfl

private theorem twoW (s : Table) : emit (p:=program s) (0:Fin 8) (W++W)=U++V := by
  rw [emit.append,show shift (p:=program s) (0:Fin 8) W.length=(4:Fin 8) by apply Fin.ext; change (0+4)%8=4; decide]
  rfl

theorem second (s : Table) (n : Nat) :
    pass (state s 0 (copies W n))=state s (phase n) (choice n) := by
  change state s (shift (p:=program s) (0:Fin 8) (copies W n).length)
    (emit (p:=program s) (0:Fin 8) (copies W n))=_
  have g : shift (p:=program s) (0:Fin 8) (copies W n).length=phase n := by
    rw [copies.length,phase]
    split <;> apply Fin.ext
    · change (0+4*n)%8=0
      omega
    change (0+4*n)%8=4
    omega
  rw [g,choice]
  by_cases e : n%2=0
  · rw [if_pos e,List.append_nil]
    conv => lhs;arg 3;arg 2;rw [show n=2*(n/2) by omega]
    rw [pair,emit.repeatWord (p:=program s) (0:Fin 8) (W++W) (ptr s 0 1)]
    rw [twoW]
  rw [if_neg e]
  have l : copies W n=copies (W++W) (n/2)++W := by
    rw [←pair,←copies.back,show 2*(n/2)+1=n by omega]
  rw [l,emit.append,emit.repeatWord (p:=program s) (0:Fin 8) (W++W) (ptr s 0 1),twoW,copies.length]
  rw [show (W++W).length=8 from rfl,ptr]
  rfl

private theorem evenBlock (s : Table) :
    emit (p:=program s) (0:Fin 8) (U++V)=input s.a := by
  rw [emit.append,show shift (p:=program s) (0:Fin 8) U.length=(4:Fin 8) by apply Fin.ext; change (0+4)%8=4; decide]
  change (input s.a++[])++[]=_
  rw [List.append_nil,List.append_nil]

private theorem oddBlock (s : Table) :
    emit (p:=program s) (4:Fin 8) (U++V)=input (s.b+s.c) := by
  rw [emit.append,show shift (p:=program s) (4:Fin 8) U.length=(0:Fin 8) by apply Fin.ext; change (4+4)%8=0; decide]
  change (input s.b++[])++(input s.c++[])=_
  rw [List.append_nil,List.append_nil,input.append]

private theorem oddEnd (s : Table) :
    emit (p:=program s) (4:Fin 8) U=input s.b := by
  change input s.b++[]=_
  rw [List.append_nil]

theorem third (s : Table) (n : Nat) :
    pass (state s (phase n) (choice n))=start s (next s n) := by
  change state s (shift (p:=program s) (phase n) (choice n).length)
    (emit (p:=program s) (phase n) (choice n))=_
  have g : shift (p:=program s) (phase n) (choice n).length=(0:Fin 8) := by
    rw [choice.length,phase]
    split <;> apply Fin.ext
    · change (0+4*n)%8=0
      omega
    change (4+4*n)%8=0
    omega
  rw [g,choice,phase,next,start]
  split
  · rw [List.append_nil,emit.repeatWord (p:=program s) (0:Fin 8) (U++V) (ptr s 0 1),evenBlock,repeatWord]
  rw [emit.append,emit.repeatWord (p:=program s) (4:Fin 8) (U++V) (ptr s 4 1),oddBlock,repeatWord,copies.length]
  rw [show (U++V).length=8 from rfl,ptr,oddEnd,←input.append]

end Rule30.DoubleRelay.Bobbin.Eight
