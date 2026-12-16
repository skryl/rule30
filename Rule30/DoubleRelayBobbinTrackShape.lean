import Rule30.DoubleRelayBobbinTrackCost

/-! Seven fixed appendants suffice. Only rule five varies, with one
literal eight-cell record per program bit and four terminal zeros. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Shape
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def table (P : Word) := Weave.program (machine P).compile
def bit (a : Bool) : Word :=
  [false,false,!a,a,false,false,false,false]
def long (P : Word) := P.flatMap bit ++ [false,false,false,false]
def appendants (P : Word) := List.ofFn (table P).rules

theorem fixed (P : Word) : appendants P =
    [[false,false,true,false,false,false,false,false,false,false,false,false],
     [false,false,false,true,false,false,false,false,false,false,false,false],
     [true,false,false,false,false,false,false,false],
     [false,true,false,false,false,false,false,false],
     [false,false,true,false,false,false,false,false,false,false,false,false],
     long P,[],[]] := by
  have h : Weave.middle ((machine P).compile.write true true)=long P := by
    change (P.map some ++ [none] ++ [] ++ []).flatMap Weave.record=_
    rw [List.append_nil,List.append_nil,List.flatMap_append,List.flatMap_map]
    have e : (fun a : Bool => Weave.record (some a))=bit := by funext b;cases b <;> rfl
    rw [e];rfl
  change [_,_,_,_,_,Weave.middle ((machine P).compile.write true true),_,_]=_
  rw [h]
  rfl

theorem bit_length (a : Bool) : (bit a).length=8 := rfl

theorem payload_length (P : Word) : (P.flatMap bit).length=8*P.length := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    rw [List.flatMap_cons,List.length_append,bit_length,ih,List.length_cons,Nat.mul_succ]
    omega

theorem long_length (P : Word) : (long P).length=8*P.length+4 := by
  rw [long,List.length_append,payload_length]
  rfl

theorem lengths (P : Word) :
    (appendants P).map List.length=[12,12,8,8,12,8*P.length+4,0,0] := by
  rw [fixed]
  simp only [List.map_cons,long_length]
  rfl

theorem total (P : Word) : ((appendants P).map List.length).sum=8*P.length+56 := by
  rw [lengths]
  simp only [List.sum_cons,List.sum_nil]
  omega

theorem start (P w : Word) :
    Weave.start (machine P).compile (false,w)=CTS.initial (table P) (Weave.input w) := rfl

variable {α : Type} (a : Alphabet α) (c : Controller α)

theorem size : ((appendants (a.program c)).map List.length).sum=8*a.size c+56 := by
  rw [total,a.program_length c]

theorem bound : ((appendants (a.program c)).map List.length).sum≤
    512*(3*a.n+2)*((a.maxOutput c+2)*(1+80*(3*a.n+2)))+56 := by
  rw [total,show 512*(3*a.n+2)=8*(64*(3*a.n+2)) by omega,Nat.mul_assoc 8 (64*_)]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (a.program_bound c)) _

end Rule30.DoubleRelay.Bobbin.Track.Shape
