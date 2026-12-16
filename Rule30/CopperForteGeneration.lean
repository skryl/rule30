import Rule30.CopperScaleResult

/-! Exact occupancy of a phase-four high during the Latch odd sweep. Only prefix high count and total width enter the tape length. The next command adds eleven net bits. -/
namespace Rule30.Copper.Forte
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Weave (input middle)
def population (w : Word) := (w.filter id).length
def fragment (P u : Word) := middle (u.flatMap ((Track.Latch.machine P).compile.write true))
def extent (P : Word) (r i n : Nat) := 8*(r-i)+(12*i+8*P.length*n)
def queue (P w : Word) (i : Nat) :=
  iterateSource CTS.next (Weave.start (Track.Latch.machine P).compile (true,w)) (8*i)
structure Composing {p : CTS.Program} (s : CTS.Config p) (L : Nat) : Prop where
  phase : s.phase.val=4
  high : s.tape.head?=some true
  now : s.tape.length=L
  next : (CTS.next s).tape.length=L+11

theorem emitted (P u : Word) :
    (fragment P u).length=12*u.length+8*P.length*population u := by
  have long : (middle ((Track.Latch.machine P).compile.write true true)).length=8*P.length+12 := by
    change ((P.map some ++ [none] ++ [some false] ++ []).flatMap Weave.record).length=_
    rw [List.append_nil,List.flatMap_append,List.flatMap_append,List.flatMap_map]
    have e : (fun a : Bool => Weave.record (some a))=Track.Shape.bit := by funext b;cases b <;> rfl
    rw [e,List.append_assoc,List.length_append,Track.Shape.payload_length]
    rfl
  have short : (middle ((Track.Latch.machine P).compile.write true false)).length=12 := rfl
  induction u with
  | nil => simp [population,fragment,middle]
  | cons b u ih =>
    rw [fragment,List.flatMap_cons,middle,List.flatMap_append,List.length_append]
    change (middle ((Track.Latch.machine P).compile.write true b)).length+
      (fragment P u).length=_
    rw [ih,List.length_cons]
    cases b
    · rw [short,show population (false::u)=population u from rfl];omega
    rw [long,show population (true::u)=population u+1 from rfl,Nat.mul_succ (8*P.length)];omega

theorem passed (P u t : Word) :
    queue P (u++t) u.length=
    ⟨Weave.slot true,input t++fragment P u⟩ := by
  have h := Code.passBy (p:=Weave.program (Track.Latch.machine P).compile) (Weave.slot true) (input u) (input t)
  rw [Weave.length] at h
  rw [queue,Weave.start,Track.Mirror.encoded_append]
  change iterateSource CTS.next (⟨Weave.slot true,input u++input t⟩ : CTS.Config
    (Weave.program (Track.Latch.machine P).compile)) (8*u.length)=_
  rw [h,Weave.fixed,Weave.written]
  rfl

theorem crossing (P w : Word) (i : Nat) (h : w[i]?=some false) :
    Composing (queue P w i) (extent P w.length i (population (w.take i))) := by
  let u := w.take i
  have e : u.length=i := by
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt (List.getElem?_eq_some_iff.mp h).choose)]
  have z : (w.drop i).head?=some false := by rw [List.head?_drop,h]
  obtain ⟨t,d⟩ := List.head?_eq_some_iff.mp z
  have g : w=u++(false::t) := by rw [←d,List.take_append_drop]
  have r : queue P w i=⟨Weave.slot true,input (false::t)++fragment P u⟩ := by
    have f := passed P u (false::t)
    rw [←g,e] at f
    exact f
  have l : w.length-i=t.length+1 := by
    have o := congrArg List.length g
    rw [List.length_append,e,List.length_cons] at o
    omega
  have n : (input (false::t)++fragment P u).length=extent P w.length i (population u) := by
    rw [List.length_append,Weave.length,List.length_cons,emitted,e,extent,l]
  rw [r]
  refine ⟨rfl,rfl,n,?_⟩
  let y := (Weave.letter false).tail++(input t++fragment P u)
  have q : (true::y).length=extent P w.length i (population u) := n
  change (y++Track.Latch.suffix).length=extent P w.length i (population u)+11
  rw [List.length_cons] at q
  rw [List.length_append,show Track.Latch.suffix.length=12 from rfl]
  omega

end Rule30.Copper.Forte
