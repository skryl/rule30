import Rule30.BobbinWheelRun

/-! A literal input pair chooses each initial trit. The remaining
slots are a fixed bank and one more rotating group. The same
physical alarm and moving simulation work for every trit vector. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Wheel
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
open Alphabet (Mark Page atom enc)
open Tally (Index total marked clean patch)
set_option Elab.async false
set_option maxRecDepth 12000


def markOf (d : Digit) : Mark := ⟨d.val,by omega⟩
def startOf (d : Digit) : Page := [markOf d,3,3]
def initial (v : Tape) := v.flatMap startOf
def codeOf (d : Digit) : Word := [decide (d=2),decide (d=1)]
def bits (v : Tape) := v.flatMap codeOf
def choose (a b : Bool) : Digit := if a then 2 else if b then 1 else 0
def decode : Nat → Word → Tape
  | 0,_ => []
  | k+1,a::b::w => choose a b::decode k w
  | k+1,_ => 0::decode k []

def program (v : Tape) := v++(strip v.length++group)

theorem decoded (v : Tape) : decode v.length (bits v)=v := by
  have l (d : Digit) : choose (decide (d=2)) (decide (d=1))=d := by decide +revert
  induction v with
  | nil => rfl
  | cons d v ih =>
    change choose (decide (d=2)) (decide (d=1))::decode v.length (bits v)=_
    rw [l,ih]

theorem decodeSize (n : Nat) (w : Word) : (decode n w).length=n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    cases w with
    | nil => rw [decode,List.length_cons,ih] <;> simp
    | cons a w => cases w <;> rw [decode,List.length_cons,ih] <;> simp

theorem fixedSize (v : Tape) :
    (bits v).length=2*v.length ∧ (initial v).length=3*v.length ∧ Alphabet.count (initial v)=v.length := by
  have h (d : Digit) : Alphabet.active (markOf d)=1 := by decide +revert
  induction v with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons d v ih =>
    refine ⟨?_,?_,?_⟩
    · rw [bits,List.flatMap_cons,List.length_append,←bits,ih.1,
        show (codeOf d).length=2 from rfl,List.length_cons]
      omega
    · rw [initial,List.flatMap_cons,List.length_append,←initial,ih.2.1,
        show (startOf d).length=3 from rfl,List.length_cons]
      omega
    change Alphabet.count (markOf d::3::3::initial v)=_
    rw [Alphabet.count,Alphabet.count,Alphabet.count,h,show Alphabet.active 3=0 from rfl,
      ih.2.2,List.length_cons]
    omega

theorem entry (v : Tape) : layer v 0=enc (initial v) := by
  have z (d : Digit) : slot d 0=enc (startOf d) := by decide +revert
  induction v with
  | nil => rfl
  | cons d v ih =>
    rw [layerCons,z,ih,initial,initial,List.flatMap_cons]
    exact List.flatMap_append.symm

theorem mounted (v : Tape) : layer (program v) 0=page 0 v.length (initial v) := by
  rw [program,layerAppend,layerAppend,entry,←List.append_assoc]
  rfl

theorem lengthProgram (v : Tape) : (program v).length=v.length+4*extent v.length+4 := by
  rw [program,List.length_append,List.length_append,strip,slots,
    show group.length=4 from rfl,Nat.add_assoc]

theorem nonempty (v : Tape) : program v≠[] := by
  intro h
  have g := lengthProgram v
  rw [h,List.length_nil] at g
  omega

def device (f : Word → Bool) (n : Nat) : Port where
  accept := f
  code _ y := raw (program (decode n y))
  size := 15*(n+4*extent n+4)+4
  width _ _ := by rw [rawSize,lengthProgram,decodeSize]
  safe _ _ _ := ongoing (loaded _) (nonempty _)

variable (f : Word → Bool) (x : Word) (v : Tape)

def seed := Weft.seed (device f v.length).task x (bits v)
def start := Trit.start (device f v.length) x (bits v)
def atSweep := date (start f x v) 0 v.length (initial v)
def state (n : Nat) := rotate (initial v) n

theorem code : (device f v.length).code x (bits v)=raw (program v) := by
  change raw (program (decode v.length (bits v)))=_
  rw [decoded]

theorem installed (e : f x=false) :
    track (seed f x v) (start f x v) 0 v.length (initial v) := by
  have h := Trit.initial _ _ _ (show (device f v.length).accept x=false from e) (code f x v)
  exact continues h.1 (h.2.trans (mounted v))


end Rule30.ForwardLoom.Bobbin.Trit.Wheel
