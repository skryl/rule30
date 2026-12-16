import Rule30.DoubleRelayBobbinTrackLatchDuoSignal

/-! The padded table still has seven fixed appendants and one variable
appendant. Each program bit contributes a sixteen-command record. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

theorem shift (u : Word) {i j : Nat} (e : i%4=j%4) : stretch i u=stretch j u := by
  induction u generalizing i j with
  | nil => rfl
  | cons b u ih =>
    rw [stretch,stretch,ih (i:=i+1) (j:=j+1) (by omega),pre,pre,post,post,e]

theorem append (i : Nat) (u v : Word) :
    stretch i (u++v)=stretch i u++stretch (i+u.length) v := by
  induction u generalizing i with
  | nil => rw [List.nil_append,stretch,List.nil_append,List.length_nil,Nat.add_zero]
  | cons b u ih =>
    rw [List.cons_append,stretch,stretch,ih,List.append_assoc,List.cons_append,List.append_assoc,
      List.length_cons,show i+1+u.length=i+(u.length+1) by omega]

theorem split (u v : Word) (e : u.length%4=0) :
    stretch 0 (u++v)=stretch 0 u++stretch 0 v := by
  rw [append,shift v (i:=0+u.length) (j:=0) (by omega)]

def heavy (b : Bool) := Shape.bit b ++ Z 8
def ending := suffix ++ Z 8

theorem heavy_length (P : Word) : (P.flatMap heavy).length=16*P.length := by
  induction P with
  | nil => rfl
  | cons b P ih =>
    rw [List.flatMap_cons,List.length_append,ih,show (heavy b).length=16 from rfl,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem payload (P : Word) :
    stretch 0 (P.flatMap Shape.bit ++ suffix)=P.flatMap heavy ++ ending := by
  induction P with
  | nil => rfl
  | cons b P ih =>
    rw [List.flatMap_cons,List.append_assoc,split _ _ (by cases b <;> rfl),ih,
      List.flatMap_cons,List.append_assoc]
    cases b <;> rfl

theorem rules (P : Word) : List.ofFn (program P).rules =
    [[false,false,true,false,false,false,false,false,false,false,false,false] ++ Z 8,
     [false,false,false,true,false,false,false,false,false,false,false,false] ++ Z 8,
     Z 16 ++ Weave.letter false,Z 16 ++ Weave.letter true,
     ending,P.flatMap heavy ++ ending,[],[]] := by
  have a : List.ofFn (program P).rules=(List.ofFn (table P).rules).map (stretch 0) := rfl
  rw [a,Latch.rules]
  simp only [List.map_cons,List.map_nil,payload]
  rfl

theorem lengths (P : Word) :
    (List.ofFn (program P).rules).map List.length=[20,20,24,24,20,16*P.length+20,0,0] := by
  rw [rules]
  simp only [List.map_cons,List.map_nil,List.length_append,heavy_length]
  rfl

theorem encode (v : Word) : tape v=v.flatMap (fun b => Z 16 ++ Weave.letter b) := by
  unfold tape
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [Weave.input,List.flatMap_cons,List.flatMap_cons,←Weave.input,
      split _ _ (by cases b <;> rfl),ih]
    cases b <;> rfl

theorem size (v : Word) : (tape v).length=24*v.length := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [encode,List.flatMap_cons,List.length_append,←encode,ih,List.length_cons,Nat.mul_succ]
    rw [Nat.add_comm]
    cases b <;> rfl

theorem clock_size (P : Word) (t : Tuned P) :
    (Queue.panel (program P)).P=2^(384*P.length+476) := by
  have y : Queue.widths (program P)=
      ((List.ofFn (program P).rules).map List.length).map (fun n => 3*n-2) := by
    simp only [Queue.widths,TrackChime.bits];rfl
  have a : Queue.width (program P)=48*P.length+59 := by
    rw [Queue.width,y,lengths]
    simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil]
    simp only [show Nat.max=(Max.max : Nat → Nat → Nat) from rfl]
    unfold Tuned at t
    omega
  change 2*2^((Queue.data (program P)).length+2-3)*2^4=_
  rw [←Nat.pow_succ',←Nat.pow_add,Queue.length,a,show (program P).size=8 from rfl]
  congr 1
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo
