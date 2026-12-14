import Rule30.WatchMotionCheck

/-!
Two moving physical bits, readable at payload offsets 3 and 35.
The three control words will give a cyclic shift, a three-cycle,
and a rank-three map of the four possible states.
-/
namespace Rule30.Watched.Control.Motion.Duet

open Store FeedRail

abbrev State := Fin 4

def word : State → Nat
  | 0 => 0x480073757
  | 1 => 0x2b3397c353f
  | 2 => 0xfc80073757
  | _ => 0x39b397c353f

def first (i : State) := i.val.testBit 0
def second (i : State) := i.val.testBit 1
def Holds (x : Nat) (i : State) := x%2^42=word i
def encode (i : State) (extra : Nat) := word i+2^42*extra

inductive OpCode
  | turn
  | cycle
  | merge
  deriving DecidableEq, Repr

def perm (a b c d : State) : State → State
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def act : OpCode → State → State
  | .turn => perm 1 2 3 0
  | .cycle => perm 3 1 0 2
  | .merge => perm 1 0 1 3

def packet : OpCode → Program
  | .turn => stage 0 0 0 0 1
  | .cycle => stage 0 0 0 0 4 ++ stage 50 772269325926367 0 0 7
  | .merge => stage 44 8690863988089 0 0 6

def certificate (o : OpCode) (i : State) (limit : Nat) :=
  check limit 42 (· == word (act o i)) (packet o) ⟨42,[word i]⟩

theorem certified {i : State} {x limit : Nat} {o : OpCode}
    (a : certificate o i limit=true) (h : Holds x i) :
    legal (packet o) x=true ∧ Holds (result (packet o) x) (act o i) := by
  obtain ⟨b,c⟩ := sound (x:=x) (p:=⟨42,[word i]⟩) (List.mem_singleton.mpr h) a
  exact ⟨b,beq_iff_eq.mp c⟩

theorem valid (i : State) (extra : Nat) : Holds (encode i extra) i := by
  have k : ∀ j : State, word j<2^42 := by decide
  have v := k i
  unfold Holds encode;omega

theorem Holds.tag {x : Nat} {i : State} (h : Holds x i) : Twelve.Tag x (first i) := by
  have a : ∀ j : State, word j%2^13=Twelve.pattern (first j) := by decide
  unfold Twelve.Tag
  rw [←a,←h];omega

theorem Holds.cells {x : Nat} {i : State} (h : Holds x i) :
    x.testBit 3=first i ∧ x.testBit 35=second i := by
  have a : ∀ j : State, (word j).testBit 35=second j := by decide
  exact ⟨h.tag.value,(Match.same (n:=42) h 35 (by decide)).trans (a i)⟩

end Rule30.Watched.Control.Motion.Duet
