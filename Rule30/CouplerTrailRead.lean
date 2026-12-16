import Rule30.CouplerTrail

/-! The read itself occurs inside the printed tail. All ten
extra zeros per earlier tile are present in the real tape. -/
namespace Rule30.Coupler.Corridor.Trail
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)
open ForwardLoom.Bobbin (blank offset tip)
open ForwardLoom.Bobbin.Fifo (scan children sweep birth printedAt)
open HiddenTile.Ivy.Fifo (table tick)
local notation "cursor" => ForwardLoom.Bobbin.Fifo.phase

variable (w : Word) (a b : Bool)

def old (a b : Bool) := printed (tail a b)
def more (a b : Bool) := children (scan 1 ((old a b).take 6)).ones
def last (a b : Bool) := children (scan 1 (old a b)).ones

theorem lookup :
    6<(old a b).length ∧ (old a b)[6]?=some (a==b) ∧
      (old a b).length-6+(more a b).length≤29 ∧ last a b≠[] := by
  cases a <;> cases b <;> decide +kernel

theorem actual :
    atStep w a b (date w.length)=(old a b).drop 6++padding w.length++more a b := by
  have z : line source (input w a b) (260*w.length+61)=
      (old a b).take 6++((old a b).drop 6++padding w.length) := by
    rw [←List.append_assoc,List.take_append_drop]
    exact before w a b
  have h := sweep z
  have l := (lookup a b).1
  rw [List.length_take,Nat.min_eq_left (by omega),
    show 260*w.length+61+6=date w.length by unfold date;omega,
    show cursor (260*w.length+61)=1 by apply Fin.ext;change (260*w.length+61)%5=1;omega] at h
  exact h

theorem size :
    (atStep w a b (date w.length)).length≤10*w.length+29 := by
  have h := (lookup a b).2.2.1
  rw [actual,List.length_append,List.length_append,List.length_drop,padding,
    List.length_replicate]
  omega

theorem generated :
    ∃ u,atStep w a b (date w.length)=(a==b)::u ∧
      atStep w a b (date w.length+1)=u++(if a=b then ForwardLoom.Bobbin.X else []) := by
  have g := offset (input w a b) (old a b) (padding w.length) (260*w.length+61)
    6 (before w a b) (lookup a b).1
  rw [show 260*w.length+61+6=date w.length by unfold date;omega,(lookup a b).2.1] at g
  change line source (input w a b) (date w.length)≠[] ∧
    tip (line source (input w a b) (date w.length))=(a==b) at g
  have h : table source (date w.length)=ForwardLoom.Bobbin.X := by
    change birth (cursor (date w.length))=_
    rw [show cursor (date w.length)=2 by apply Fin.ext;change (260*w.length+67)%5=2;omega]
    rfl
  change ∃ u,line source (input w a b) (date w.length)=(a==b)::u ∧
    line source (input w a b) (date w.length+1)=_
  rw [HiddenTile.Ivy.Fifo.tick,h]
  cases e : line source (input w a b) (date w.length) with
  | nil => exact False.elim (g.1 e)
  | cons c u =>
    rw [e] at g
    have z : c=(a==b) := g.2
    subst c
    refine ⟨u,rfl,?_⟩
    cases a <;> cases b <;> simp [HiddenTile.Ivy.Fifo.takeOne]

def endTime (a b : Bool) := 61+(old a b).length

theorem tailDone :
    atStep w a b (260*w.length+endTime a b)=padding w.length++last a b := by
  have h := sweep (w:=input w a b) (t:=260*w.length+61) (before w a b)
  rw [Nat.add_assoc,show cursor (260*w.length+61)=1 by
    apply Fin.ext;change (260*w.length+61)%5=1;omega] at h
  exact h

theorem restored :
    atStep w a b (270*w.length+endTime a b)=atStep [] a b (endTime a b) := by
  let t := 260*w.length+endTime a b
  have z := sweep (w:=input w a b) (t:=t) (tailDone w a b)
  have no (n t : Nat) : (scan (cursor t) (List.replicate n false)).ones=[] := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,scan,←ForwardLoom.Bobbin.Fifo.phase.add]
      exact ih (t+1)
  rw [padding,List.length_replicate,no,show children []=[] by rfl,
    List.append_nil,show t+10*w.length=270*w.length+endTime a b by unfold t;omega] at z
  have v := tailDone [] a b
  rw [List.length_nil,Nat.mul_zero,Nat.zero_add] at v
  exact z.trans v.symm

end Rule30.Coupler.Corridor.Trail
