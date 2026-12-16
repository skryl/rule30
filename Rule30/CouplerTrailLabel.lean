import Rule30.CouplerTrailResult

/-! All equal-width labels yield distinct true launch dates.
The physical preparation absorbs that variation while delivering
the same copy number for fixed comparison inputs and extension. -/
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

variable (w v : Word) (a b : Bool) (r : Nat)

theorem rawAge (c : Bool) :
    body (input (c::w) a b)=body (raw c)+2^300*body (input w a b) := by
  rw [nextInput,Queue.append,(tileMod c).2]

theorem distinct (h : w.length=v.length) (u : body (input w a b)=body (input v a b)) :
    w=v := by
  induction w generalizing v with
  | nil => exact (List.eq_nil_of_length_eq_zero h.symm).symm
  | cons c w ih =>
    cases v with
    | nil => simp at h
    | cons d v =>
      rw [rawAge,rawAge] at u
      have f := congrArg (fun n : Nat => n%2^300) u
      dsimp only at f
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at f
      have z : c=d := by
        cases c <;> cases d
        · rfl
        · exact False.elim ((by decide +kernel :
            body (raw false)%2^300≠body (raw true)%2^300) f)
        · exact False.elim ((by decide +kernel :
            body (raw true)%2^300≠body (raw false)%2^300) f)
        rfl
      subst d
      have e := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 300) (Nat.add_left_cancel u)
      rw [List.length_cons,List.length_cons] at h
      rw [ih v (by omega) e]

theorem sameTape (h : w.length=v.length) :
    atStep w a b (date w.length)=atStep v a b (date v.length) := by
  rw [actual,actual,h]

theorem sameEcho (h : w.length=v.length) : copies w a b r=copies v a b r := by
  rw [copies,copies,sameTape w v a b h,h]

theorem different (h : w.length=v.length)
    (l : moment (records w a b) (date w.length)=moment (records v a b) (date v.length)) :
    w=v := by
  have x := current w a b
  have y := current v a b
  rw [Bobbin.moment,Bobbin.moment] at l
  have z : elapsed source (input w a b) (date w.length)=
      elapsed source (input v a b) (date v.length) :=
    Nat.eq_of_mul_eq_mul_left Bobbin.positive l
  rw [z,sameTape w v a b h,h,←y] at x
  have e := Nat.add_right_cancel x
  rw [formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul] at e
  exact distinct w v a b h (Nat.add_right_cancel e)

theorem differentDepth (h : w.length=v.length) (l : depth w a b r=depth v a b r) :
    w=v := by
  have x := (timings w a b r).2
  rw [l,(timings v a b r).2] at x
  have z := Nat.eq_of_mul_eq_mul_left Bobbin.positive x
  have e := echo w a b r
  rw [←actualAge,←z,h,actualAge,←echo] at e
  have g := Nat.add_right_cancel e
  rw [formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul] at g
  exact distinct w v a b h (Nat.add_right_cancel g)

end Rule30.Coupler.Corridor.Trail
