import Rule30.PentaVeilRun

/-! Two full sweeps with a readable write position. The three
relevant blocks are complementary data, an identical generated
pair, and either nothing or a self-reproducing four-bit word. -/
namespace Rule30.Penta.Heddle
open HiddenTile.Ivy.Fifo (Word line table)
set_option Elab.async false

def loom : CTS.Program where
  size := 2
  positive := by decide
  rules i := [decide (i.val=1),decide (i.val=1)]

def block (v : Word) : Nat → Word
  | 0 => []
  | n+1 => v++block v n

def input (b : Bool) (n : Nat) := block [b,!b] n
def output (b : Bool) (n : Nat) := block [!b,!b] n
def reply (b : Bool) : Word := if b then [] else [false,false,true,true]
def tape (b : Bool) (n : Nat) := line loom (input b n)

theorem move (v : Word) (n : Nat) : block v n++v=block v (n+1) := by
  induction n with
  | zero => simp [block]
  | succ n ih => rw [block.eq_2 v n,List.append_assoc,ih];rfl

theorem count (v : Word) (n : Nat) : (block v n).length=n*v.length := by
  induction n with
  | zero => simp [block]
  | succ n ih => rw [block,List.length_append,ih,Nat.succ_mul];omega

theorem even (i : Nat) : table loom (2*i)=[false,false] := by
  change [decide (2*i%2=1),decide (2*i%2=1)]=_
  rw [decide_eq_false (by omega)]

theorem odd (i : Nat) : table loom (2*i+1)=[true,true] := by
  change [decide ((2*i+1)%2=1),decide ((2*i+1)%2=1)]=_
  rw [decide_eq_true (by omega)]

theorem pairStep (w v : Word) (i : Nat) (a b : Bool)
    (e : line loom w (2*i)=a::b::v) :
    line loom w (2*i+2)=v++(Veil.issue loom (2*i) a++Veil.issue loom (2*i+1) b) := by
  have y := Veil.update _ _ _ _ _ e
  rw [List.cons_append] at y
  rw [Veil.update _ _ _ _ _ y,List.append_assoc]

theorem written (b : Bool) (i : Nat) :
    Veil.issue loom (2*i) b++Veil.issue loom (2*i+1) (!b)=[!b,!b] := by
  rw [Veil.issue,Veil.issue,even,odd];cases b <;> rfl

theorem answered (b : Bool) (i : Nat) :
    Veil.issue loom (2*i) (!b)++Veil.issue loom (2*i+1) (!b)=reply b := by
  rw [Veil.issue,Veil.issue,even,odd];cases b <;> rfl

variable (b : Bool) (n : Nat)

theorem first (i : Nat) (l : i≤n) :
    tape b n (2*i)=input b (n-i)++output b i := by
  induction i with
  | zero => simp [output,block,show tape b n (2*0)=input b n by rfl]
  | succ i ih =>
    have h := ih (by omega)
    rw [show n-i=n-(i+1)+1 by omega,input,block] at h
    have x : line loom (input b n) (2*i)=b::(!b)::(input b (n-(i+1))++output b i) := h
    rw [tape,show 2*(i+1)=2*i+2 by omega,pairStep _ _ _ _ _ x,
      written,List.append_assoc,output,output,move]

theorem midway : tape b n (2*n)=output b n := by
  rw [first b n n (Nat.le_refl _),Nat.sub_self];rfl

theorem second (i : Nat) (l : i≤n) :
    tape b n (2*(n+i))=output b (n-i)++block (reply b) i := by
  induction i with
  | zero => rw [Nat.add_zero,midway,Nat.sub_zero,block,List.append_nil]
  | succ i ih =>
    have h := ih (by omega)
    rw [show n-i=n-(i+1)+1 by omega,output,block] at h
    have x : line loom (input b n) (2*(n+i))=
        (!b)::(!b)::(output b (n-(i+1))++block (reply b) i) := h
    rw [tape,show 2*(n+(i+1))=2*(n+i)+2 by omega,pairStep _ _ _ _ _ x,
      answered,List.append_assoc,move]

theorem result : tape b n (4*n)=block (reply b) n := by
  rw [show 4*n=2*(n+n) by omega,second b n n (Nat.le_refl _),Nat.sub_self];rfl

end Rule30.Penta.Heddle
