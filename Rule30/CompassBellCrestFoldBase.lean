import Rule30.CompassBellCrestSplitCompare

/-!
A fixed eight-phase binary cyclic tag table. Every comparison
checks one further digit of two unary tallies. On a tie it
writes the shorter tallies and the next test into the queue.
A separate Thue–Morse word grows throughout.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
open Pulse (Word)
open Plan (Target)
open Aligned (colours)

def U := Split.token 4 0
def D := Split.token 4 2
def S := Split.token 8 1
def P := Split.token 8 3
def Q := Split.token 8 7

def rules (q : Fin 8) : Word :=
  match q.val with
  | 1 => S
  | 2 => D
  | 3 => P++Q
  | 4 => U
  | 7 => Q++P
  | _ => []

def target : Target where
  prog := ⟨8,by decide,rules⟩
  mark := ⟨5,by decide⟩
  width := 16
  expands := by decide
  fits := by decide +kernel

abbrev Phase := target.Phase
def phase (p : Bool) : Phase := if p then ⟨4,by decide⟩ else ⟨0,by decide⟩
def start := phase false
def Block (q r : Phase) (u v : Word) :=
  Aligned.shift target q u.length=r ∧ target.mark∉colours target q u ∧
    (colours target q u).flatMap target.prog.rules=v
def Cut (q : Phase) (w : Word) (i : Nat) :=
  ∃ u v z,w=u++true::v ∧ u.length=i ∧ Block q target.mark u z

variable {q r s : Phase} {u v w z : Word} {i : Nat}

theorem stay (q : Phase) : Block q q [] [] :=
  ⟨Aligned.still target q 0 (by decide),by simp [colours],rfl⟩

theorem Block.append (a : Block q r u v) (b : Block r s w z) :
    Block q s (u++w) (v++z) := by
  rw [Block,Aligned.split,a.1,List.mem_append,not_or,List.flatMap_append,a.2.2,b.2.2]
  refine ⟨?_,⟨a.2.1,b.2.1⟩,rfl⟩
  rw [List.length_append,←b.1,←a.1]
  apply Fin.ext
  simp only [Aligned.shift,Nat.mod_add_mod,Nat.add_assoc]

theorem Cut.append (c : Cut q u i) (v : Word) : Cut q (u++v) i := by
  obtain ⟨w,x,y,rfl,rfl,b⟩ := c
  exact ⟨w,x++v,y,by rw [List.append_assoc];rfl,rfl,b⟩

theorem Cut.prepend (c : Cut r u i) (k : Block q r v z) :
    Cut q (v++u) (v.length+i) := by
  obtain ⟨w,x,y,rfl,rfl,b⟩ := c
  exact ⟨v++w,x,z++y,by rw [List.append_assoc],List.length_append,k.append b⟩

def symbol (b : Bool) := if b then U else D
def mirror : Word → Word
  | [] => S
  | b::u => symbol b++mirror u++symbol (!b)

theorem size (b : Bool) : (symbol b).length=4 := by cases b <;> rfl

theorem pass (p b : Bool) :
    Block (phase p) (phase (!p)) (symbol b) (if p=b then symbol b else []) := by
  cases p <;> cases b <;> unfold Block <;> decide +kernel

theorem mirrored (p : Bool) (u : Word) (e : u.length%2=p.toNat) :
    Block (phase p) (phase p) (mirror u) (mirror (Split.half p u)) := by
  induction u generalizing p with
  | nil =>
    cases p
    · unfold Block;decide +kernel
    contradiction
  | cons b u ih =>
    rw [List.length_cons] at e
    have q : u.length%2=(!p).toNat := by cases p <;> simp at e ⊢ <;> omega
    have g := ((pass p b).append (ih (!p) q)).append (pass (!p) (!b))
    rw [mirror,Split.half]
    cases p <;> cases b <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,
      Bool.true_eq_false,if_true,if_false,List.nil_append,List.append_nil,mirror] at * <;> exact g

theorem marked (p : Bool) (u : Word) (e : u.length%2≠p.toNat) :
    Cut (phase p) (mirror u) (4*u.length+1) := by
  induction u generalizing p with
  | nil =>
    cases p
    · exact False.elim (e rfl)
    exact ⟨[false],List.replicate 6 false,[],rfl,rfl,by unfold Block;decide +kernel⟩
  | cons b u ih =>
    rw [List.length_cons] at e
    have q : u.length%2≠(!p).toNat := by cases p <;> simp at e ⊢ <;> omega
    have g := ((ih (!p) q).prepend (pass p b)).append (symbol (!b))
    rw [size] at g
    rw [mirror,List.length_cons,show 4*(u.length+1)+1=4+(4*u.length+1) by omega]
    exact g

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
