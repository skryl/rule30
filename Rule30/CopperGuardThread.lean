import Rule30.CopperGuardCompactSize

/-!
A delayed protective choice with many possible locations. A pair
in a slot has equal source lengths and differs by exactly one bit.
After that bit, an unproductive high identifies the slot. Both
branches generate and rewrite ordinary 1000 records.
-/
namespace Rule30.Copper.GuardThread
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardBatch (zeros rep copies plainJoin)
open Siren (plain packet Tape)

def A : Word := [true,false,false,false]
def B : Word := [false,false,false,true]
def I : Word := [false,true,false,false]
def D (b : Bool) : Word := [false,true,!b,true]

def tag : Plan.Target where
  prog := ⟨4,by decide,fun i => if i.val=1 then A else if i.val=2 then B else []⟩
  mark := ⟨0,by decide⟩
  width := 4
  expands := by decide
  fits := by
    intro i
    change (if i.val=1 then A else if i.val=2 then B else []).length≤4
    split
    · decide
    split <;> decide

def records (r : Nat) := rep A r
def buffer (r : Nat) := plain (records r)
def pad (s j : Nat) := 4*(s-j)+1
def source (s j : Nat) (b : Bool) :=
  rep I j++D b++rep I (s-j)++zeros (pad s j)
def virtual (s : Nat) := rep I (s+1)++[false]
def program := (Siren.target tag).prog
def start (s j : Nat) (b : Bool) := CTS.initial tag.prog (source s j b)
def input (s j : Nat) (b : Bool) := Siren.encode (source s j b)
def current (s j : Nat) (b : Bool) := state program (input s j b)
def span (s j : Nat) := 4*j+4+4*(s-j)+pad s j
def choice (j : Nat) := 4*j+2
def test (s : Nat) := 8*s+9
def mark (s : Nat) := test s+3
def meet (s : Nat) := test s+4+4*(s+1)
def rank (s : Nat) := 4*meet s
def train (s : Nat) := Siren.flag++Siren.render (buffer (s+1))

theorem join {α : Type} (u : List α) (n m : Nat) :
    rep u n++rep u m=rep u (n+m) := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,List.append_assoc,ih,Nat.succ_add];rfl

theorem buffers (n m : Nat) : buffer n++buffer m=buffer (n+m) := by
  rw [buffer,buffer,buffer,records,records,records,←plainJoin,join]

theorem length (r : Nat) : (records r).length=4*r := by
  rw [records,copies,show A.length=4 from rfl,Nat.mul_comm]

theorem extent (r : Nat) : (Siren.render (buffer r)).length=16*r := by
  rw [Siren.length,buffer,Siren.plain,List.length_map,length];omega

theorem shape (s j : Nat) (b : Bool) :
    (source s j b).length=span s j ∧ (input s j b).length=4*span s j := by
  have v : (source s j b).length=span s j := by
    rw [source,List.length_append,List.length_append,List.length_append,copies,copies,
      show I.length=4 from rfl,show (D b).length=4 from rfl,zeros,List.length_replicate]
    unfold span;omega
  exact ⟨v,by rw [input,Siren.size,v]⟩

theorem timing (s j : Nat) (h : j≤s) :
    span s j+4*(j+1)=test s ∧ span s j%4=1 ∧
    test s%4=1 ∧ meet s%4=1 ∧ choice j<span s j ∧ span s j<mark s ∧ mark s<meet s := by
  unfold span pad choice mark meet test
  omega

theorem oneBit (s j : Nat) :
    ∃ v u : Word, v.length=choice j ∧ ∀ b, source s j b=v++(!b)::u := by
  refine ⟨rep I j++[false,true],true::(rep I (s-j)++zeros (pad s j)),?_,?_⟩
  · rw [List.length_append,copies,show I.length=4 from rfl,choice,Nat.mul_comm];rfl
  intro b
  simp only [source,List.append_assoc,D,List.cons_append,List.nil_append]

theorem oneEncoded (s j : Nat) :
    ∃ v u : Word, v.length=4*choice j ∧ ∀ b, input s j b=v++(!b)::u := by
  obtain ⟨v,u,e,f⟩ := oneBit s j
  refine ⟨Siren.encode v,false::false::false::Siren.encode u,
    by rw [Siren.size,e],fun b => ?_⟩
  rw [input,f,Siren.encode,plainJoin,Siren.join];rfl

end Rule30.Copper.GuardThread
