import Rule30.Plan.Pass

/-!
Implement a token table with eight phases by an ordinary binary cyclic
tag system. The current phase selects an appendant. Only the length
of the token advances the phase. One designated token at phase zero
is the marked bit.
-/
namespace Rule30.Watched.Control.Seven.Tag

abbrev Phase := Fin 8
abbrev Bits := List Bool

structure Table (α : Type) where
  tokens : List α
  complete : ∀ a, a ∈ tokens
  flag : α
  delta : α → Phase
  output : Phase → α → List α

variable {α : Type} [DecidableEq α]

private def index (a : α) : List α → Nat
  | [] => 0
  | b::bs => if a=b then 0 else index a bs+1

private theorem lookup {a : α} {xs : List α} (h : a ∈ xs) :
    index a xs<xs.length ∧ xs[index a xs]?=some a := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    by_cases e : a=b
    · subst a;simp [index]
    have t := ih ((List.mem_cons.mp h).resolve_left e)
    rw [index,if_neg e,List.length_cons,List.getElem?_cons_succ]
    exact ⟨by omega,t.2⟩

namespace Table

variable (t : Table α)

def base := t.tokens.length
def addr (a : α) := index a t.tokens

theorem small (a : α) : t.addr a<t.base := (lookup (t.complete a)).1
theorem positive : 0<t.base := Nat.lt_of_le_of_lt (Nat.zero_le _) (t.small t.flag)

def width (a : α) := t.base*(8+(t.delta a).val)

def token (a : α) : Bits :=
  List.replicate (t.addr a) false ++ true ::
    List.replicate (t.width a-t.addr a-1) false

def encode (xs : List α) : Bits := xs.flatMap t.token

def size := t.base*8
theorem valid : 0<t.size := Nat.mul_pos t.positive (by decide)
def slot (j : Nat) : Fin t.size := ⟨j%t.size,Nat.mod_lt _ t.valid⟩
def boundary (q : Phase) := t.base*q.val
def position (q : Phase) (a : α) := t.boundary q+t.addr a

theorem inside (q : Phase) (a : α) : t.position q a<t.size := by
  have l : t.base*(q.val+1)≤t.base*8 := Nat.mul_le_mul_left _ q.isLt
  rw [Nat.mul_succ] at l
  unfold position boundary size
  have := t.small a
  omega

def phase (i : Fin t.size) : Phase := ⟨(i.val/t.base)%8,by omega⟩
def read (i : Fin t.size) : α := t.tokens[i.val%t.base]?.getD t.flag

theorem decode (q : Phase) (a : α) :
    t.phase (t.slot (t.position q a))=q ∧ t.read (t.slot (t.position q a))=a := by
  have s : (t.slot (t.position q a)).val=t.position q a := Nat.mod_eq_of_lt (t.inside q a)
  have e : t.position q a=t.addr a+t.base*q.val := Nat.add_comm _ _
  refine ⟨Fin.ext ?_,?_⟩
  · change ((t.slot (t.position q a)).val/t.base)%8=q.val
    rw [s,e,Nat.add_mul_div_left _ _ t.positive,Nat.div_eq_of_lt (t.small _),
      Nat.zero_add,Nat.mod_eq_of_lt q.isLt]
  rw [read,s,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (t.small a)]
  exact congrArg (fun z => Option.getD z t.flag) (lookup (t.complete a)).2

theorem spacing (a : α) : t.addr a<t.width a := by
  have h := t.small a
  rw [width,Nat.mul_add]
  omega

theorem fresh (q : Phase) (a : α) :
    t.slot (t.boundary q+t.width a)=t.slot (t.boundary (q+t.delta a)) := by
  apply Fin.ext
  change (t.base*q.val+t.base*(8+(t.delta a).val))%(t.base*8)=
    (t.base*(q+t.delta a).val)%(t.base*8)
  rw [←Nat.mul_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Fin.val_add]
  congr 1
  omega

def program : CTS.Program where
  size := t.size
  positive := t.valid
  rules i := t.encode (t.output (t.phase i) (t.read i))

theorem rule (q : Phase) (a : α) :
    t.program.rules (t.slot (t.position q a))=t.encode (t.output q a) := by
  obtain ⟨u,v⟩ := t.decode q a
  change t.encode (t.output _ _)=_
  rw [u,v]

def raw (j : Nat) (w : Bits) : CTS.Config t.program := ⟨t.slot j,w⟩

def state (q : Phase) (xs : List α) := t.raw (t.boundary q) (t.encode xs)

def mark : Fin t.program.size := t.slot (t.position 0 t.flag)
def Mark (c : CTS.Config t.program) := c.phase=t.mark ∧ c.tape.head?=some true
def reach (q : Phase) (xs : List α) := Halts CTS.next t.Mark (t.state q xs)

private def bound : Nat → Nat
  | 0 => 0
  | n+1 => bound n + (t.program.rules (t.slot n)).length

private theorem fits (i : Nat) (n : Nat) (h : i<n) :
    (t.program.rules (t.slot i)).length≤t.bound n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bound]
    by_cases e : i=n
    · subst i;omega
    have g := ih (by omega)
    omega

def target : Plan.Target where
  prog := t.program
  mark := t.mark
  width := 2+t.bound t.size
  expands := Nat.le_add_right _ _
  fits := by
    intro i
    have a := t.fits i.val t.size i.isLt
    have e : t.slot i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [e] at a
    exact Nat.le_trans a (Nat.le_add_left _ _)

theorem initial (xs : List α) : t.state 0 xs=CTS.initial t.program (t.encode xs) := by
  rw [state,boundary,show (0:Phase).val=0 from rfl,Nat.mul_zero]
  rfl

end Table
end Rule30.Watched.Control.Seven.Tag
