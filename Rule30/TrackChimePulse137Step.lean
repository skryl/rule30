import Rule30.TrackChimeFuseWait

namespace Rule30.TrackChime.Pulse137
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
open Rally (sel spread)
open FanIn (pop Spike)

/-! Each surviving pulse carries a position modulo 137.
The output is halved in these coordinates in either phase. -/

def P : Word := Z 68 ++ true::Z 68
def M := Latch.machine P
def lead : Word → Nat
  | [] => 0
  | true::_ => 0
  | false::v => lead v + 1

def push (p a b : Bool) : Word :=
  if p then false::(if b then P else []) else [a]

theorem pair (p a b : Bool) (v : Word) :
    M.turn (p,a::b::v)=
      ((M.turn (p,v)).1,push p a b ++ (M.turn (p,v)).2) := by
  cases p <;> rfl

theorem sum (u v : Word) : pop (u++v)=pop u+pop v := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons a u ih => rw [List.cons_append,pop,ih,pop,Nat.add_assoc]

theorem facts (p a b : Bool) :
    pop (push p a b)=(if p then b else a).toNat ∧
    (push p a b).length=1+(if p then 137*b.toNat else 0) := by
  cases p <;> cases a <;> cases b <;> decide +kernel

theorem account (p : Bool) (v : Word) :
    let z := M.turn (p,v)
    z.1=(p ^^ decide (v.length%2=1)) ∧
    pop z.2≤pop v ∧
    2*z.2.length=v.length+v.length%2+(if p then 274*pop z.2 else 0) := by
  induction v using thin.induct with
  | case1 => cases p <;> decide
  | case2 a => cases p <;> cases a <;> decide
  | case3 a b v ih =>
    rw [pair]
    dsimp only at ih ⊢
    rw [sum,(facts p a b).1,List.length_append,(facts p a b).2,
      List.length_cons,List.length_cons,pop,pop,show (v.length+1+1)%2=v.length%2 by omega]
    refine ⟨ih.1,?_⟩
    cases p <;> simp only [Bool.false_eq_true,if_false,if_true] at ih ⊢ <;> omega

theorem leading (p : Bool) (v : Word) (e : pop (M.turn (p,v)).2=pop v) (l : 0<pop v) :
    2*lead (M.turn (p,v)).2=lead v+(if p then 137 else 0) := by
  induction v using thin.induct with
  | case1 => contradiction
  | case2 a =>
    cases p <;> cases a
    · contradiction
    · rfl
    · contradiction
    · contradiction
  | case3 a b v ih =>
    have d := (account p v).2.1
    rw [pair] at e ⊢
    dsimp only at e ⊢
    rw [sum,(facts p a b).1,pop,pop] at e
    rw [pop,pop] at l
    cases p <;> cases a <;> cases b <;>
      simp only [Bool.false_eq_true,if_false,if_true,Bool.toNat_false,Bool.toNat_true] at e l ⊢
    · rw [show push false false false=[false] from rfl,List.cons_append,List.nil_append,
        lead,lead,lead]
      have := ih (by omega) (by omega)
      simp only [Bool.false_eq_true,if_false,if_true] at this
      omega
    · omega
    · rfl
    · omega
    · rw [show push true false false=[false] from rfl,List.cons_append,List.nil_append,
        lead,lead,lead]
      have := ih (by omega) (by omega)
      simp only [Bool.false_eq_true,if_false,if_true] at this
      omega
    · rfl
    · omega
    · omega

end Rule30.TrackChime.Pulse137
