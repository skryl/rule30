import Rule30.CanalWedgeSignal
import Rule30.CopperDuoResult

namespace Rule30.Coupler.Wedge.Drain
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open DoubleTape (Returns)
open Copper
open Copper.Pad (program)
open Copper.Loop (pairs token sizePairs Setup)
open Pulse (Word)
open Queue.Binary (age body elapsed)
open Queue.Flare.Focus.Path (live state plus successor)
set_option maxRecDepth 6000
set_option Elab.async false

/-! Sixteen independent combinations. The same two appendants as
Flare Resend Drain. A complete pass generates four fields. -/
structure Label where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq

def dark : Label := ⟨true,true,true,true⟩
def shine (l : Label) := accept (!l.d) (!l.c) (!l.b) l.a

def raw3 (a : Bool) : Word :=
  if a then [true,false,false,true,false,false]
  else [false,true,false,true,false,true]

def code (l : Label) : Word :=
  raw3 l.a ++
  (if l.b then [true,false,true,false,false,true,false,false,false,false]
    else [false,true,false,true,false,true,true,false,false,false]) ++
  (if l.c then raw3 true else [false,true,true,false,false,false]) ++ raw3 (!l.d)

def fields (l : Label) : Word :=
  [l.a,false,false,l.b,false,l.b,!l.b,false,l.c,!l.c,false,!l.d,false,false]

def rounds (n : Nat) := 2*n+3
def count (n : Nat) := 28+2*rounds n+1
def tape (n : Nat) (l : Label) := code l ++ pairs (rounds n) ++ [false]
def written (n : Nat) (l : Label) := fields l ++ pairs (rounds n)
def current (n : Nat) (l : Label) := state program (tape n l)

def cfg (b : Bool) (v : Word) : CTS.Config program :=
  if b then Pad.second v else Pad.first v

def emit (p b : Bool) : Word :=
  if b then (if p then [false] else token) else []

def scan : Bool → Word → Bool × Word
  | p,[] => (p,[])
  | p,a::u =>
    let y := scan (!p) u
    (y.1, emit p a ++ y.2)

theorem join (p : Bool) (u v : Word) :
    scan p (u++v)=
    let a := scan p u
    let b := scan a.1 v
    (b.1,a.2++b.2) := by
  induction u generalizing p with
  | nil => simp [scan]
  | cons a u ih => simp [scan,ih,List.append_assoc]

theorem passage (p : Bool) (u v : Word) :
    iterateSource CTS.next (cfg p (u++v)) u.length=
    cfg (scan p u).1 (v++(scan p u).2) := by
  induction u generalizing p v with
  | nil => simp [iterateSource,scan]
  | cons a u ih =>
    have e : CTS.next (cfg p (a::u++v))=cfg (!p) (u++(v++emit p a)) := by
      cases p <;> cases a <;> simp [cfg,emit,Pad.first,Pad.second,Pad.target,program,
        CTS.initial,CTS.next,token,List.append_assoc]
    rw [List.length_cons,iterateSource,e,ih,List.append_assoc,scan]

theorem complete (p : Bool) (u : Word) :
    iterateSource CTS.next (cfg p u) u.length=cfg (scan p u).1 (scan p u).2 := by
  simpa using passage p u []

end Rule30.Coupler.Wedge.Drain
