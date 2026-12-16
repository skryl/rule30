import Rule30.CopperEchoCode

/-! The first or any subsequent low guard emits a fresh full guard on its third command. Changing the exclusive high inhibits that write. -/
namespace Rule30.Copper.Echo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add)
open GuardFork (blocks zeros)
open Atlas (large span)
set_option maxRecDepth 4096
variable (p : Program) (k : Nat) (first a : Bool) (v : Word)

def rest := (!first)::(!first && a)::(zeros (span p-6)++v)
def fresh := if a then [] else label p false
def arm := a::(rest p first a v++fresh p a)

theorem two :
    after (cfg p (24*k) (guard p first a++v)) 2=
      cfg p (24*k+2) ((!a)::a::rest p first a v) := by
  change CTS.next (CTS.next (cfg p (24*k) (false::(!first)::(!a)::a::rest p first a v)))=_
  rw [step,if_neg Bool.false_ne_true,List.append_nil,step,slot p k 1 (by decide : 1<17)]
  cases first <;> simp <;> rfl

theorem three :
    after (cfg p (24*k) (guard p first a++v)) 3=
      cfg p (24*k+3) (arm p first a v) := by
  rw [show 3=2+1 from rfl,add,two]
  change CTS.next (cfg p (24*k+2) ((!a)::a::rest p first a v))=_
  rw [step,slot p k 2 (by decide)]
  cases a <;> rfl

theorem writer :
    CTS.next (cfg p (24*k+2) (true::false::rest p false false v))=
      cfg p (24*k+3) ((false::rest p false false v)++label p false) := by
  rw [step,slot p k 2 (by decide)]
  rfl

theorem erased :
    CTS.next (cfg p (24*k+2) (false::false::rest p false false v))=
      cfg p (24*k+3) (false::rest p false false v) := by
  rw [step,if_neg Bool.false_ne_true,List.append_nil]

theorem four :
    after (cfg p (24*k) (guard p first a++v)) 4=
      cfg p (24*k+4) (rest p first a v++label p a) := by
  rw [show 4=3+1 from rfl,add,three]
  change CTS.next (cfg p (24*k+3) (a::(rest p first a v++fresh p a)))=_
  rw [step,slot p k 3 (by decide)]
  cases a <;> simp [fresh]

theorem renewed :
    after (cfg p (24*k) (guard p first a++v)) (span p)=
      cfg p (24*k) (v++label p a) := by
  have z := large p
  have d : span p=4+(2+(span p-6)) := by omega
  conv => lhs;arg 2;rw [d]
  rw [add,four,add,rest,List.cons_append,List.cons_append,List.append_assoc]
  change after (CTS.next (CTS.next (cfg p (24*k+4)
      ((!first)::(!first && a)::(zeros (span p-6)++(v++label p a)))))) _=_
  rw [step,slot p k 4 (by decide),
    show (if (!first)=true then (if 4=2 then label p false else
      if 4=3 then label p true else []) else [])=[] by simp,List.append_nil,
    step,slot p k 5 (by decide),
    show (if (!first && a)=true then (if 5=2 then label p false else
      if 5=3 then label p true else []) else [])=[] by simp,List.append_nil,
    skip,show 24*k+4+1+1+(span p-6)=24*k+1*span p by omega,cyclic]

end Rule30.Copper.Echo
