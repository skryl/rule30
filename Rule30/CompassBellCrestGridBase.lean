import Rule30.CompassBellCrestSplitEncoding

/-!
Preserve the length of each mirrored pair. An eliminated symbol
writes a 36-bit padding token on the mirrored side. A surviving
symbol writes 18 bits on each side. The source comparison pass
then starts at exactly the same command for all operands.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid
open Pulse (Word)
open Plan (Target)
open Aligned (colours)

def V := token 18 10
def W := token 18 16
def N := token 36 11

def rules (q : Fin 36) : Word :=
  match q.val with
  | 24 => C
  | 1 => G
  | 20 => U
  | 3 | 15 => D
  | 4 => P++Q
  | 5 => Q++P
  | 11 | 29 | 10 | 34 => N
  | 28 => V
  | 16 => W
  | _ => []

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

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid
