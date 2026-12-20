import Rule30.BobbinLogicReturnCyclerDoubler
import Rule30.BobbinLogicReturnCyclerLaunch

/-! A common finite clock applies arbitrary hold/double instructions.
Every initial bank size is valid. A final read can convert the
result to a base-five operand. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Doubler
open Action (act below rep)
open Drift (Sends)
open Calls.Tail.Resonance.Quotient (entry)
set_option Elab.async false
set_option maxRecDepth 15000

def frames (xs : Tape) := xs.flatMap (fun i => 0::i::route)
def paths (xs : Tape) := xs.flatMap path
def doubles (xs : Tape) := (xs.filter (·==4)).length

theorem closes (xs : Tape) : 0::paths xs=frames xs++[0] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 0::((x::(route++[0]))++paths xs)=((0::x::route)++frames xs)++[0]
    simp only [List.cons_append,List.append_assoc,List.singleton_append,List.nil_append,ih]

theorem lengths (xs : Tape) :
    (frames xs).length=87*xs.length ∧ (paths xs).length=87*xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    change ((0::x::route)++frames xs).length=_ ∧ (path x++paths xs).length=_
    simp only [List.length_append,
      ih.1,ih.2,show (path x).length=87 by rfl,List.length_cons,
      show route.length=85 by rfl]
    constructor <;> omega

theorem evolve (xs : Tape) (n : Nat) :
    Sends (paths xs) (rep gate n) (paths xs) (rep gate (2^(doubles xs)*n)) := by
  induction xs generalizing n with
  | nil => rw [show doubles []=0 from rfl,Nat.pow_zero,Nat.one_mul]; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have e : 2^(doubles (x::xs)) = 2^(doubles xs)*factor x := by
      by_cases h : x=4
      · simp [doubles,h,factor,Nat.pow_succ]
      · simp [doubles,h,factor]
    rw [e,Nat.mul_assoc]
    exact (bank x n).thenRun (ih _)

def state (v : Tape) (n : Nat) : State := ⟨0,v++rep gate n⟩

theorem run {xs v w : Tape} (h : Sends (frames xs) v (paths xs) w) (n : Nat) :
    turns (state v n) (87*xs.length) = state w (2^(doubles xs)*n) := by
  have d := h.join (evolve xs n)
  have z := Scale.closes (p:=0) (q:=0) (a:=v++rep gate n) (i:=frames xs)
    (by rw [d.1,closes])
  rw [(lengths xs).1,d.2] at z
  exact z

def setup (xs w : Tape) := Drift.convert (frames xs) (paths xs) w

theorem supplied (xs w : Tape) : Sends (frames xs) (setup xs w) (paths xs) w :=
  Drift.realizes _ _ _ ((lengths xs).1.trans (lengths xs).2.symm)

def input (xs w : Tape) (n : Nat) := Energy.literal 0 (setup xs w++rep gate n)

theorem binary (xs w : Tape) (n : Nat) :
    let a := input xs w n
    Fifo.read a (stamp a (87*xs.length))=state w (2^(doubles xs)*n) := by
  dsimp only
  rw [Fifo.exact,input,Energy.install]
  exact run (supplied xs w) n

theorem checkpoint (xs ys w : Tape) (n : Nat) :
    let x := input (xs++ys) w n
    ∃v,Sends (frames ys) v (paths ys) w ∧
      Fifo.read x (stamp x (87*xs.length))=state v (2^(doubles xs)*n) := by
  dsimp only
  obtain ⟨a,b⟩ := supplied (xs++ys) w
  have u : frames (xs++ys)=frames xs++frames ys := List.flatMap_append
  have t : paths (xs++ys)=paths xs++paths ys := List.flatMap_append
  rw [u,t,Action.extend] at a
  rw [u,Action.below.append] at b
  have d := congrArg (List.take (87*xs.length)) a
  rw [←(lengths xs).2] at d
  have len : (act (setup (xs++ys) w) (frames xs)).length=(paths xs).length := by
    rw [Action.length,(lengths xs).1,(lengths xs).2]
  rw [List.take_left,←len,List.take_left] at d
  rw [d,List.append_cancel_left_eq] at a
  refine ⟨_,⟨a,b⟩,?_⟩
  rw [Fifo.exact,input,Energy.install]
  exact run (xs:=xs) ⟨d,rfl⟩ n

set_option maxHeartbeats 9000000 in
theorem readout :
    Sends (packet .charged 0) gate (packet .charged 0) (result .charged) := by
  apply Reel.sound
  decide +kernel

theorem convert (t : Tape) (n : Nat) :
    turns (state (Cycler.setup .charged t) n) 55=turn (entry 0 t n) := by
  have a : Sends (clock .charged) (Cycler.setup .charged t) (packet .charged 0) t :=
    Drift.realizes _ _ _ (by simp [clock,packet])
  have b := a.join (Scale.copies readout n)
  have h := Scale.closes (a:=Cycler.setup .charged t ++ rep gate n) (p:=0) (q:=0)
    (i:=clock .charged) (by rw [b.1];rfl)
  rw [b.2,show (clock .charged).length=54 by rfl] at h
  rw [state,show 55=54+1 by rfl,turns,h]
  have e := Rebase.inside 0 n 0 t []
  rw [List.append_nil,List.append_nil,show Rebase.scalar 0=1 from rfl,Nat.one_mul] at e
  exact e

theorem launch (xs t : Tape) (n : Nat) :
    let a := input xs (Cycler.setup .charged t) n
    Fifo.read a (stamp a (87*xs.length+55))=turn (entry 0 t (2^(doubles xs)*n)) := by
  dsimp only
  rw [Fifo.exact,turns.add,←Fifo.exact,binary,convert]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Doubler
