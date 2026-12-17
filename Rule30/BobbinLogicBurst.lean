import Rule30.BobbinLogicResult
import Rule30.DoubleRelayBobbinTrackFixedVolume

/-! A long appendant can be triggered at consecutive eight-bit
letters of a genuine phase-four launch. Every probe here is reached
from a phase-zero input consisting of ordinary Weave letters. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block.Burst
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false

def field (P w : Word) : CTS.Config (Shape.table P) := ⟨Weave.slot true,w⟩

def insert : Word → Word
  | [] => [true]
  | b::w => b::false::insert w

theorem select (v : Word) : thin (insert v)=v++[true] ∧ (insert v).length%2=1 := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    rw [insert,thin,ih.1,List.length_cons,List.length_cons]
    exact ⟨rfl,by omega⟩

theorem reached (P v : Word) :
    ∃t,iterateSource CTS.next (CTS.initial (Shape.table P) (Weave.input (insert v))) t=
      field P (Weave.input (v++[true])) := by
  refine ⟨Weave.clock (machine P).compile (false,insert v) 1,?_⟩
  have e := (machine P).reached (false,insert v) 1
  rw [Weave.Machine.state,Weave.Machine.state,halve,(select v).1,(select v).2] at e
  exact e

private theorem fifth (P : Word) :
    (Shape.table P).rules ⟨5,by change 5<8;decide⟩=Shape.long P :=
  congrArg (fun t : List Word => t[5]!) (Shape.fixed P)

theorem one (P t : Word) :
    iterateSource CTS.next (field P (Weave.letter true++t)) 8=
      field P (t++Shape.long P) := by
  simp [iterateSource,field,CTS.next,Weave.letter,Weave.slot]
  exact ⟨Fin.ext (by change 12%8=4;decide),fifth P⟩

theorem consecutive (P t : Word) (n : Nat) :
    iterateSource CTS.next (field P (copies (Weave.letter true) n++t)) (8*n)=
      field P (t++copies (Shape.long P) n) := by
  induction n generalizing t with
  | zero => exact congrArg (field P) (List.append_nil t).symm
  | succ n ih =>
    rw [copies,List.append_assoc,Nat.mul_succ,Nat.add_comm (8*n) 8,Code.plus,one,
      List.append_assoc,ih,List.append_assoc,copies]

def probe (n m : Nat) := List.replicate n true++List.replicate (m+1) false
def start (P : Word) (n m : Nat) := field P (Weave.input (probe n m++[true]))
def stop (P : Word) (n m : Nat) :=
  field P (copies (Weave.letter false) (m+1)++Weave.letter true++copies (Shape.long P) n)

theorem letters (n : Nat) (b : Bool) :
    Weave.input (List.replicate n b)=copies (Weave.letter b) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,Weave.input,List.flatMap_cons,←Weave.input,ih,copies]

theorem initial (P : Word) (n m : Nat) :
    (start P n m).tape=copies (Weave.letter true) n++
      copies (Weave.letter false) (m+1)++Weave.letter true := by
  change Weave.input _=_
  simp only [probe,Weave.input,List.flatMap_append,List.flatMap_singleton]
  rw [←Weave.input,←Weave.input,letters,letters]

theorem actual (P : Word) (n m : Nat) :
    iterateSource CTS.next (start P n m) (8*n)=stop P n m := by
  have e : start P n m=field P (copies (Weave.letter true) n++
      copies (Weave.letter false) (m+1)++Weave.letter true) :=
    congrArg (field P) (initial P n m)
  rw [e,List.append_assoc,consecutive,stop]

theorem lower : 16≤Fixed.P.length :=
  Nat.le_trans (by decide : 16≤2^51) Fixed.payload_min

end Rule30.ForwardLoom.Bobbin.Fifo.Block.Burst
