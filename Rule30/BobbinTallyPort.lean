import Rule30.BobbinTallyCause

/-! All settings of a given arity have a common sequence of sweep
widths. Each slot in the raw program depends on at most one of the
payload bits. No Hamming weight enters the encoder. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Tally
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
set_option Elab.async false


def base (c : Bool) (a : Word) := layout c a []
def extra (c : Bool) (a : Word) := (base c a).flatMap others
def program (c : Bool) (a : Word) := layout c a (extra c a)
def groups (n : Nat) := 1+n+span n+2

def pad : Nat → Word → Word
  | 0,_ => []
  | n+1,[] => false::pad n []
  | n+1,x::xs => x::pad n xs

theorem padLength (n : Nat) (a : Word) : (pad n a).length=n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => cases a <;> rw [pad,List.length_cons,ih]

theorem fits (a : Word) : pad a.length a=a := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.length_cons,pad,ih]

theorem common (v : Tape) (n : Nat) :
    (layer v n).length+(layer (v.flatMap others) n).length=width v.length n := by
  induction v with
  | nil => simp [layer,width]
  | cons d v ih =>
    rw [layerCons,List.flatMap_cons,layerAppend,List.length_append,List.length_append,
      List.length_cons,width,Nat.mul_succ _ v.length]
    have := tripleWidth d n
    unfold width at ih
    omega

theorem longer (v : Tape) : (v.flatMap others).length=2*v.length := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
      show (others d).length=2 from rfl]
    omega

theorem aligned (c : Bool) (a : Word) :
    program c a=base c a++(base c a).flatMap others := by
  simp [program,base,layout,last,extra]

theorem baseLength (c : Bool) (a : Word) : (base c a).length=groups a.length := by
  simp [base,layout,front,last,groups,packets]
  omega

theorem fixed (c : Bool) (a : Word) : (program c a).length=3*groups a.length := by
  rw [aligned,List.length_append,longer,baseLength]
  omega

theorem balanced (c : Bool) (a : Word) : Balanced (program c a) (groups a.length) := by
  intro n
  rw [aligned,layerAppend,List.length_append,common,baseLength]

theorem nonempty (c : Bool) (a : Word) : program c a≠[] := List.cons_ne_nil _ _

def device (f : Word → Bool) (n : Nat) : Port where
  accept := f
  code _ y := raw (program (y.headD false) (pad n y.tail))
  size := 15*(3*groups n)+4
  width _ _ := by rw [rawSize,fixed,padLength]
  safe _ _ _ := ongoing (loaded _) (nonempty _ _)

variable (f : Word → Bool) (x : Word) (c : Bool) (a : Word)

theorem code : (device f a.length).code x (c::a)=raw (program c a) := by
  change raw (program c (pad a.length a))=_
  rw [fits]

def date (n t : Nat) :=
  sweep (device f n) x (false::zeroesBits n) (program false (zeroesBits n)) t
where zeroesBits (n : Nat) := List.replicate n false

theorem sameDate (t : Nat) :
    sweep (device f a.length) x (c::a) (program c a) t=date f x a.length t := by
  have p := balanced false (date.zeroesBits a.length)
  rw [date.zeroesBits,List.length_replicate] at p
  have q := sameTime (balanced c a) p (start (device f a.length) x (c::a)) t
  have eq : (c::a).length=(false::date.zeroesBits a.length).length := by
    rw [List.length_cons,List.length_cons,date.zeroesBits,List.length_replicate]
  have h : start (device f a.length) x (c::a)=start (device f a.length) x (false::date.zeroesBits a.length) := by
    unfold start Port.offset Weft.launch
    rw [eq]
  unfold date sweep
  rw [←h]
  exact q


end Rule30.ForwardLoom.Bobbin.Trit.Tally
