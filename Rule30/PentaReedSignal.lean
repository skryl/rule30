import Rule30.PentaReedUniversal

/-! Five states recognize all alarm dates. The machine reads one
octal date, low digit first. Reaching that date is a separate, external
scheduling problem requiring unbounded integers. -/
namespace Rule30.Penta.Reed
open Veil (scan)
set_option Elab.async false

inductive State where
  | start | seek | expect | accept | reject
  deriving DecidableEq

def feed : State → Nat → State
  | .start,d => if d=0 then .reject else if d=1 then .expect else .seek
  | .seek,d => if d=1 then .expect else .seek
  | .expect,d => if d=1 then .accept else .reject
  | .accept,_ => .accept
  | .reject,_ => .reject

def digits (t : Nat) : List Nat :=
  if h : 0<t then t%8 :: digits (t/8) else []
termination_by t
decreasing_by exact Nat.div_lt_self h (by decide)

def alarm (t : Nat) := decide ((digits t).foldl feed State.start=.accept)

private theorem yes (w : List Nat) :
    w.foldl feed State.accept=.accept := by
  induction w with
  | nil => rfl
  | cons d w ih => exact ih

private theorem no (w : List Nat) :
    w.foldl feed State.reject=.reject := by
  induction w with
  | nil => rfl
  | cons d w ih => exact ih

private theorem expect (t : Nat) :
    (digits t).foldl feed State.expect=.accept ↔ t%8=1 := by
  by_cases a : 0<t
  · rw [digits,dif_pos a,List.foldl_cons,feed]
    by_cases h : t%8=1
    · rw [if_pos h,yes];simp [h]
    rw [if_neg h,no];simp [h]
  rw [show t=0 by omega,digits]
  simp

theorem seek_ok (t : Nat) :
    (digits t).foldl feed State.seek=.accept ↔ high t%8=1 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases a : 0<t
    · rw [digits,dif_pos a,List.foldl_cons,feed,high,gap,scan,dif_pos a]
      by_cases b : t%8=1
      · rw [if_pos b,expect,if_neg (by simp [b])]
      rw [if_neg b,ih _ (Nat.div_lt_self a (by decide)),if_pos (decide_eq_true b),high,gap,
        Nat.pow_succ _ (_+1),Nat.mul_comm _ 8,←Nat.div_div_eq_div_mul]
    rw [show t=0 by omega,digits];simp [high]

theorem alarm_ok (t : Nat) : alarm t=empty t := by
  apply Bool.eq_iff_iff.mpr
  rw [alarm,empty,decide_eq_true_eq,decide_eq_true_eq,←seek_ok]
  by_cases a : 0<t
  · rw [digits,dif_pos a,List.foldl_cons,List.foldl_cons,feed,feed]
    by_cases b : t%8=0
    · rw [if_pos b,no];simp [b]
    rw [if_neg b,and_iff_right b]
  rw [show t=0 by omega,digits];simp

end Rule30.Penta.Reed
