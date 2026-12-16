import Rule30.QueueVetoCarryRun

/-! One unbounded walker starts at zero on the new clock. Length
flags are read on the unchanged low ranks. No switch of clocks,
source reload, or maximum command bound enters this recurrence. -/
namespace Rule30.QueueVeto.Carry
open Rotor.Front.Pair.Compass.Queue (Panel Fast.Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
open TrackChime
open HiddenTile.Ivy.Fifo (Word line)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000
open Penta.Veil (rank period base off Key readAt cursor width origin drop tail paint face
  parse issue fee front due digit)
namespace Reader

open Penta.Veil.Boot (seek ray last quiet offset size_start carry busy)
open Penta.Veil (earlier_live)

def request (c : Fast.Clock) (t : Nat) := c.row t (c.tap (ray (width (t+2)-1)))
def step (p : CTS.Program) (c : Fast.Clock) (t : Nat) :=
  if t%8=0 then if request c t then t+2 else 8*t+16 else advance p c t
def walk (p : CTS.Program) (c : Fast.Clock) : Nat → Nat
  | 0 => 0
  | i+1 => step p c (walk p c i)
def report (c : Fast.Clock) (t : Nat) :=
  decide (t%8≠0) && Penta.Veil.booked (cursor t) && head c t
def detects (c : Fast.Clock) := ∃i,report c (walk Penta.Pulse.source c i)=true
def Flags (c : Fast.Clock) (m : Nat) := ∀i<m,request c (seek i)=last m i

variable (p : CTS.Program) (c : Fast.Clock) (w : Word)
variable (keys : Loaded c w) (flags : Flags c w.length)
include flags

theorem seekAt (i : Nat) (h : i<w.length) : walk p c i=seek i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk,ih (by omega),step,if_pos (quiet i),flags i (by omega),
      last,decide_eq_false (by omega),if_neg (by decide),carry]

theorem entrance (h : w≠[]) : walk p c w.length=Penta.Veil.start w.length := by
  have a := List.length_pos_iff.mpr h
  obtain ⟨i,u⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt a)
  rw [u,walk,seekAt p c w flags i (by omega),step,if_pos (quiet i),
    flags i (by omega),last,decide_eq_true (by omega),if_pos rfl,Penta.Veil.Boot.offset]

theorem initial (i : Nat) (h : i<w.length) : report c (walk p c i)=false := by
  simp only [report,seekAt p c w flags i h,quiet,ne_eq,not_true_eq_false,
    decide_false,Bool.false_and]

include keys

theorem runs (k : Nat) (h : line p w k≠[]) :
    walk p c (w.length+k)=opening p c w.length k ∧ walk p c (w.length+k)%8≠0 := by
  induction k with
  | zero =>
    change w≠[] at h
    rw [Nat.add_zero,entrance p c w flags h]
    refine ⟨rfl,?_⟩
    rw [←Penta.Veil.begin_at (fun _ => false) w]
    exact busy _ _ _ _ h
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (earlier_live p w (k+1) h k (by omega))
    rw [←Nat.add_assoc,walk,step,if_neg b,a,←opening]
    refine ⟨rfl,?_⟩
    rw [(schedule p c w keys _ (earlier_live p w _ h)).2]
    exact busy _ _ _ _ h

theorem command (k : Nat) (h : line p w k≠[]) :
    let t := walk p c (w.length+k)
    t%8≠0 ∧ cursor t=k ∧ width t=k+(line p w k).length ∧
      origin t=w.length ∧ head c t=(line p w k).head?.getD false := by
  obtain ⟨a,b⟩ := runs p c w keys flags k h
  refine ⟨b,?_⟩
  dsimp only
  rw [a]
  obtain ⟨e,f,u,_⟩ := layout p c w keys _ (earlier_live p w _ h)
  exact ⟨e,f,u,read p c w keys k h⟩

theorem timed (k : Nat) (h : line p w k≠[]) :
    report c (walk p c (w.length+k))=true ↔
      (∃j,Penta.Pulse.tick j=k) ∧ (line p w k).head?=some true := by
  obtain ⟨a,b,_,_,d⟩ := command p c w keys flags k h
  simp only [report,Bool.and_eq_true,decide_eq_true_eq,a,b,d,Penta.Veil.booked_iff,true_and]
  cases (line p w k).head? with
  | none => simp
  | some v => simp [a]

theorem increasingWalk (live : ∀k,line p w k≠[]) (i : Nat) : walk p c i<walk p c (i+1) := by
  by_cases l : i<w.length
  · rw [walk,seekAt p c w flags i l,step,if_pos (quiet i)]
    split <;> omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [(runs p c w keys flags k (live k)).1,Nat.add_assoc,(runs p c w keys flags _ (live _)).1]
  have g := order p c w keys k (live k)
  exact Nat.lt_of_lt_of_le g.1 g.2.1

end Reader

end Rule30.QueueVeto.Carry
