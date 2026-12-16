import Rule30.TrackChimeCrossbarTiming

namespace Rule30.TrackChime.Rally
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)

/-! A selector followed by the fixed payload 010. -/

def U : Word := [false,true,false]
def bank : Word := [false,true,false,false]
def encode (w : Word) := w.flatMap (emit bank)
def output (w : Word) := false :: encode w
def sel (w : Word) := pick 4 2 w

theorem selected (w : Word) (l : w.length%4=1) :
    (Latch.machine U).state (false,w) 2=(false,output (sel w)) :=
  Latch.selected U w 0 l

theorem split (x y : Word) : encode (x++y)=encode x ++ encode y :=
  List.flatMap_append

theorem carry (x y : Word) : output (x++y)=output x ++ encode y := by
  rw [output,output,split,List.cons_append]

theorem blank (n : Nat) : encode (Z n)=Z n := emit_zeros _ _

theorem size (w : Word) : w.length≤(encode w).length ∧
    (encode w).length≤4*w.length ∧ (encode w).length%3=w.length%3 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [encode,List.flatMap_cons,←encode,List.length_append,List.length_cons]
    cases b <;> simp only [emit,bank,↓reduceIte,Bool.false_eq_true,
      List.length_cons,List.length_nil] <;> omega

def train (n : Nat) := encode (List.replicate n true)

theorem train_step (n : Nat) : train (n+1)=bank ++ train n := by
  rw [train,List.replicate_succ,encode,List.flatMap_cons];rfl

theorem train_size (n : Nat) : (train n).length=4*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [train_step,List.length_append,ih,show bank.length=4 by rfl];omega

theorem train_sel (n : Nat) : pick 4 1 (train n)=List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [train_step,pick_append (by decide) (by decide),
      show (1+4-bank.length%4)%4=1 by rfl,ih,List.replicate_succ]
    rfl

theorem train_one (n k : Nat) (s : k<4*n) (e : k%4=1) :
    (train n)[k]?=some true := by
  have h := pick_at_of_pos (M:=4) (by decide) 1 (train n) (k/4)
  rwa [train_sel,List.getElem?_replicate,if_pos (by omega),show 4*(k/4)+1=k by omega,
    eq_comm] at h

theorem sel_append (x y : Word) (l : x.length%4=0) :
    sel (x++y)=sel x ++ sel y := by
  rw [sel,pick_append (by decide) (by decide),l];rfl

theorem sel_extra (x : Word) (l : x.length%4=1) (n : Nat) :
    sel (x++Z (4*n))=sel x ++ Z n := by
  rw [sel,pick_append (by decide) (by decide),l,Z,pick_replicate,
    show (4*n+4-1-(2+4-1)%4)/4=n by omega]
  rfl

theorem sel_train (x : Word) (l : x.length%4=1) (n : Nat) :
    sel (x++train n)=sel x ++ List.replicate n true := by
  rw [sel,pick_append (by decide) (by decide),l,show (2+4-1)%4=1 by rfl,train_sel];rfl

def spread : Word → Word
  | [] => [false]
  | b::w => [false,false,b,false] ++ spread w

theorem spread_size (w : Word) : (spread w).length=4*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [spread,List.length_append,ih,List.length_cons]
    change 4+(4*w.length+1)=4*(w.length+1)+1
    omega

theorem spread_sel (w : Word) : sel (spread w)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [spread,sel_append _ _ (by simp),ih]
    have h : sel [false,false,b,false]=[b] := by cases b <;> decide +kernel
    rw [h];rfl

end Rule30.TrackChime.Rally
