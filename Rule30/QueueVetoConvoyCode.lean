import Rule30.QueueVetoDeliveryResult

/-! A one-bit phase shift in a fixed twelve-rule tag system. Both
inputs first manufacture a sequence of ordinary source words. They
differ in a single decision to insert six zeroes before those words. -/
namespace Rule30.QueueVeto.Convoy
open Rotor.Front.Pair.Compass hiding after
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
set_option maxRecDepth 8192

def zeros : Word := [false,false,false,false,false,false]
def a : Word := [true,false,true,false,false,false]++zeros
def z : Word := [true,false,false,false,false,false,false,true,false,false,false,false]
def rule (i : Nat) : Word := match i with
  | 2 => [true]
  | 3 => a
  | 4 => z
  | 5 => zeros
  | 6 => z
  | 7 => [false]
  | _ => []

def tag : Plan.Target where
  prog := ⟨12, by decide,fun i => rule i.val⟩
  mark := ⟨0,by decide⟩
  width := 12
  expands := by decide
  fits := by
    change ∀ i : Fin 12, (rule i.val).length≤12
    decide

def prelude (b : Bool) : Word := [false,false,false,false,false,b]++zeros
def nextA : Word := [false,false,false,true,false,false]++zeros
def nextZ : Word := [false,false,false,false,true,false]++zeros

def copies {α} (v : List α) : Nat → List α
  | 0 => []
  | n+1 => v++copies v n
def width (n : Nat) := 12*(n+1)
def source (b : Bool) (n : Nat) := prelude b++copies nextA (width n)++nextZ
def start (b : Bool) (n : Nat) := CTS.initial tag.prog (source b n)
def program := (Siren.target tag).prog
def input (b : Bool) (n : Nat) := Siren.encode (source b n)
def current (b : Bool) (n : Nat) := state program (input b n)
def block (u : Tape) := packet tag 0 u

theorem single (n : Nat) :
    ∃ x y : Word, x.length=5 ∧ ∀ b, source b n=x++b::y :=
  ⟨[false,false,false,false,false],zeros++copies nextA (width n)++nextZ,rfl,
    fun _ => rfl⟩

theorem copies_add {α} (v : List α) (j k : Nat) :
    copies v (j+k)=copies v j++copies v k := by
  induction j with
  | zero => simp [copies]
  | succ j ih => rw [Nat.succ_add,copies,copies,ih,List.append_assoc]

theorem copies_mul {α} (v : List α) (j k : Nat) :
    copies v (j*k)=copies (copies v j) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,Nat.add_comm,copies_add,ih,copies]

theorem copies_tail {α} (v : List α) (n : Nat) :
    copies v (n+1)=copies v n++v := by rw [copies_add];simp [copies]

theorem flatten (u v : Word) : plain (u++v)=plain u++plain v := List.map_append

theorem packs (u : Word) (n : Nat) : plain (copies u n)=copies (plain u) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,flatten,ih,copies]

def batch : Nat → Tape → Tape
  | _,[] => []
  | j,v::u => Siren.write tag j v++batch (j+1) u

theorem scan (j : Nat) (u v : Tape) :
    after (packet tag j (u++v)) (4*u.length)=
    packet tag (j+u.length) (v++batch j u) := by
  induction u generalizing j v with
  | nil => simp [after,iterateSource,batch]
  | cons t u ih =>
    rw [List.cons_append,List.length_cons,show 4*(u.length+1)=4+4*u.length by omega,
      Siren.add _ 4,Siren.cycle,List.append_assoc,ih,
      show j+1+u.length=j+(u.length+1) by omega,batch,List.append_assoc]

theorem dozen (u v : Tape) (l : u.length=12) :
    after (block (u++v)) 48=block (v++batch 0 u) := by
  have h := scan 0 u v
  rw [l] at h
  exact h

theorem sweep (u v : Tape) (l : u.length=12) (k : Nat) :
    after (block (copies u k++v)) (48*k)=block (v++copies (batch 0 u) k) := by
  induction k generalizing v with
  | zero => simp [Nat.mul_zero,copies,after,iterateSource]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (48*k),copies,List.append_assoc,Siren.add,dozen _ _ l,
      List.append_assoc,ih,List.append_assoc,copies]

theorem boot (b : Bool) (n : Nat) :
    current b n 0=block (plain (prelude b)++copies (plain nextA) (width n)++plain nextZ) := by
  have h := Siren.source tag (source b n)
  rw [source,flatten,flatten,packs] at h
  exact h

end Rule30.QueueVeto.Convoy
