import Rule30.CompassBellCrestClimbFrame

/-!
A six-symbol clocked comparison compiled into 36 binary
appendants. Only one phase, 15, is marked. All formulas use
literal source words with one high per token.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
open Pulse (Word)
open Plan (Target)
open Aligned (colours)

def token (n i : Nat) : Word := List.replicate i false++true::List.replicate (n-i-1) false
def C := token 12 0
def G := token 24 1
def U := token 18 2
def D := token 18 3
def P := token 36 4
def Q := token 36 5

def rules (q : Fin 36) : Word :=
  match q.val%6 with
  | 0 => if q.val/6=4 then C else []
  | 1 => if q.val/6=0 then G else []
  | 2 => if q.val/6%2=1 then U else []
  | 3 => if q.val/6%2=0 then D else []
  | 4 => P++Q
  | _ => Q++P

def target : Target where
  prog := ⟨36,by decide,rules⟩
  mark := ⟨15,by decide⟩
  width := 72
  expands := by decide
  fits := by decide +kernel

abbrev Phase := target.Phase
def phase (p : Bool) : Phase := if p then ⟨18,by decide⟩ else ⟨0,by decide⟩
def start := phase false
def middle : Phase := ⟨12,by decide⟩
def Block (q r : Phase) (u v : Word) :=
  Aligned.shift target q u.length=r ∧ target.mark∉colours target q u ∧
    (colours target q u).flatMap target.prog.rules=v

variable {q r s : Phase} {u v w z : Word}

theorem stay (q : Phase) : Block q q [] [] :=
  ⟨Aligned.still target q 0 (by decide),by simp [colours],rfl⟩

theorem Block.append (a : Block q r u v) (b : Block r s w z) :
    Block q s (u++w) (v++z) := by
  rw [Block,Aligned.split,a.1,List.mem_append,not_or,List.flatMap_append,a.2.2,b.2.2]
  refine ⟨?_,⟨a.2.1,b.2.1⟩,rfl⟩
  rw [List.length_append,←b.1,←a.1]
  apply Fin.ext
  simp only [Aligned.shift,Nat.mod_add_mod,Nat.add_assoc]

def copies (u : Word) : Nat → Word
  | 0 => []
  | n+1 => u++copies u n

theorem size (u : Word) (n : Nat) : (copies u n).length=n*u.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem triple (w : Word) (h : Block start start (w++w++w) w) (k : Nat) :
    Block start start (copies w (3*k)) (copies w k) := by
  induction k with
  | zero => exact stay _
  | succ k ih =>
    rw [Nat.mul_succ,copies,copies,copies,copies]
    simpa only [List.append_assoc] using h.append ih

theorem leading (k : Nat) : Block start start (copies C (3*k)) (copies C k) :=
  triple C (by unfold Block;decide +kernel) k

theorem trailing (k : Nat) : Block start start (copies G (3*k)) (copies G k) :=
  triple G (by unfold Block;decide +kernel) k

theorem endClock : Block start middle C [] ∧ Block middle start G [] := by
  unfold Block
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
