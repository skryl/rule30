import Rule30.BobbinLogicReturnCyclerTwinReader
import Rule30.BobbinLogicBranchSharp

/-! A single repeated high at residue 4. The first deviation of the
rear cursor from 1 is an event on the original five-rule queue. The
profile recurrence describes every count until that event. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false
set_option maxHeartbeats 1200000

def unit : Tape := [4]

def drive (t : Nat) : Tape := List.replicate t 1

def delta (z : Tape) : Digit := (send 0 z).write

def stepSize (z : Tape) : Nat := if delta z=0 then 1 else 5

structure Profile where
  order : Nat
  labels : Tape

def nextRow (x : Profile) : Profile :=
  ⟨x.order+(if delta x.labels=0 then 0 else 1),
    (send 1 (rep x.labels (stepSize x.labels))).ones⟩

def profile : Nat → Profile
  | 0 => ⟨0,unit⟩
  | n+1 => nextRow (profile n)

def width (t : Nat) := 5^(profile t).order

def quiet (n t : Nat) : Prop := act (rep unit n) (drive t)=drive t

theorem tail (t : Nat) : drive (t+1)=drive t++[1] := by
  exact List.replicate_append_replicate.symm

theorem stride (t : Nat) :
    width (t+1)=width t*stepSize (profile t).labels := by
  simp only [width,profile,nextRow,stepSize]
  split <;> simp [Nat.pow_succ]

theorem write (z : Tape) (n : Nat) :
    (send 1 (rep z n)).write=1+phase n*delta z := by
  induction n with
  | zero =>
    exact (show ∀d : Digit, (1:Digit)=1+phase 0*d by decide) _
  | succ n ih =>
    rw [rep.back,send.append]
    change (send (send 1 (rep z n)).write z).write=_
    rw [Action.translate,ih,phase.add]
    exact (show ∀a d : Digit,1+a*d+d=1+(a+1)*d by decide) _ _

theorem returns (z : Tape) (n : Nat) :
    (send 1 (rep z n)).write=1 ↔ stepSize z ∣ n := by
  rw [write,stepSize]
  split
  · rename_i h
    rw [h]
    simp only [Nat.one_dvd,iff_true]
    exact (show ∀a : Digit,1+a*0=1 by decide) _
  rename_i h
  rw [Nat.dvd_iff_mod_eq_zero]
  exact (show ∀a d : Digit,d≠0 → (1+a*d=1 ↔ a.val=0) by decide) (phase n) _ h

theorem complete (t : Nat) : Sends (drive t) (rep unit (width t)) (drive t) (profile t).labels := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    let z := (profile t).labels
    have j := Scale.copies ih (stepSize z)
    have r := (returns z (stepSize z)).mpr (Nat.dvd_refl _)
    have v : Sends [1] (rep z (stepSize z)) [1] (send 1 (rep z (stepSize z))).ones :=
      Sends.row (congrArg (fun p => State.mk p (send 1 (rep z (stepSize z))).ones) r)
    rw [tail,stride,rep.mul]
    exact Sends.thenRun j v

theorem scaled (t m : Nat) :
    Sends (drive t) (rep unit (width t*m)) (drive t) (rep (profile t).labels m) := by
  rw [rep.mul]
  exact Scale.copies (complete t) m

theorem advance (t n : Nat) :
    quiet n (t+1) ↔ quiet n t ∧ (send 1 (below (rep unit n) (drive t))).write=1 := by
  rw [quiet,tail,Action.extend,Action.act,Action.act]
  constructor
  · intro h
    have e := congrArg List.reverse h
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append,
      List.cons.injEq,List.reverse_inj] at e
    exact e.symm
  rintro ⟨h,e⟩
  rw [show act (rep unit n) (drive t)=drive t from h,e]

theorem test (n t : Nat) : quiet n t ↔ width t ∣ n := by
  induction t with
  | zero => exact iff_of_true rfl (Nat.one_dvd _)
  | succ t ih =>
    rw [advance,ih,stride]
    constructor
    · rintro ⟨⟨m,rfl⟩,h⟩
      rw [(scaled t m).2,returns] at h
      exact Nat.mul_dvd_mul_left _ h
    · rintro ⟨m,rfl⟩
      rw [Nat.mul_assoc,(scaled t _).2,returns]
      exact ⟨Nat.dvd_mul_right ..,Nat.dvd_mul_right ..⟩

theorem limit (t : Nat) : width t ∣ 5^Branch.rank t := by
  have e := Branch.cancel unit (drive t)
  rw [show (drive t).length=t from List.length_replicate] at e
  exact (test ..).mp e

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
