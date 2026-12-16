import Rule30.DoubleRelayBobbinTrackLatchCompiler
import Rule30.DoubleRelayBobbinTrackLatchPulse

/-! Only one of the eight appendants depends on the controller.
The extra leading frame changes the input length but preserves the
linear input bound for a fixed controller. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def table (P : Word) := Weave.program (machine P).compile
def suffix : Word := [false,false,false,false,false,false,true,false,false,false,false,false]

theorem rules (P : Word) : List.ofFn (table P).rules =
    [[false,false,true,false,false,false,false,false,false,false,false,false],
     [false,false,false,true,false,false,false,false,false,false,false,false],
     [true,false,false,false,false,false,false,false],
     [false,true,false,false,false,false,false,false],
     suffix,P.flatMap Shape.bit ++ suffix,[],[]] := by
  have h : Weave.middle ((machine P).compile.write true true)=P.flatMap Shape.bit ++ suffix := by
    change (P.map some ++ [none] ++ [some false] ++ []).flatMap Weave.record=_
    rw [List.append_nil,List.flatMap_append,List.flatMap_append,List.flatMap_map]
    have e : (fun a : Bool => Weave.record (some a))=Shape.bit := by funext b;cases b <;> rfl
    rw [e,List.append_assoc]
    rfl
  change [_,_,_,_,_,Weave.middle ((machine P).compile.write true true),_,_]=_
  rw [h]
  rfl

theorem lengths (P : Word) :
    (List.ofFn (table P).rules).map List.length=[12,12,8,8,12,8*P.length+12,0,0] := by
  rw [rules]
  simp only [List.map_cons,List.map_nil,List.length_append,Shape.payload_length]
  rfl

theorem total (P : Word) :
    ((List.ofFn (table P).rules).map List.length).sum=8*(P.length+1)+56 := by
  rw [lengths]
  simp only [List.sum_cons,List.sum_nil]
  omega

variable {α : Type} (a : Alphabet α) (c : Controller α)

theorem strip_length : (strip a c).length+1=(enlarge a).size c := by
  rw [←bank_length a c,←strip_last a c,List.length_append];rfl

theorem cost : ((List.ofFn (table (strip a c)).rules).map List.length).sum=
    8*(enlarge a).size c+56 := by
  rw [total,strip_length]

theorem input_length (w : List α) : (input a c w).length=
    (enlarge a).size c+16*(enlarge a).B+((enlarge a).input c w).length := by
  rw [input,framed,List.length_append,panel,List.length_append,body_length,
    head_length_bank,bank_length,show rim a c []=[] by simp [rim],List.length_nil,Nat.add_zero]
  rfl

theorem literal_bound (w : List α) : (Weave.input (input a c w)).length≤
    8*((w.length+2)*((enlarge a).size c+20*(enlarge a).B)) := by
  rw [Weave.length,input_length,show w.length+2=w.length+1+1 by omega,Nat.succ_mul (w.length+1)]
  apply Nat.mul_le_mul_left
  have := (enlarge a).input_bound c w
  omega

theorem persists (w : List α) (j : Nat) :
    (iterateSource CTS.next (CTS.initial (table (strip a c)) (Weave.input (input a c w))) j).tape≠[] :=
  forever (strip a c) (false,input a c w) (input_nonempty a c w) j

end Rule30.DoubleRelay.Bobbin.Track.Latch
