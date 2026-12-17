import Rule30.TrackPairReadSnapshotPacked

/-! Three time-addressed snapshot readers. The first uses only
arithmetic for the width. The other two use the table's tap calibration.
Exactly one row is passed to the test. -/
namespace Rule30.TrackPairRead.Snapshot
open Rotor.Front.Pair.Compass
open Queue (Panel panel)
open Pulse (Word)
open TrackFlag.Walk (valid wins date epoch offer phase)
open TrackFlag.Glide (P)
set_option Elab.async false
set_option maxHeartbeats 2100000

inductive Mode where
  | interval
  | calibrated
  | pairs

def cost (mode : Mode) (p : CTS.Program) (m : Nat) : Nat :=
  match mode with
  | .interval => 16*P p*height m
  | .calibrated => (panel p).distance (3*m+3)-1
  | .pairs => 2*(m+1)

def inspect (mode : Mode) (p : CTS.Program) (m t : Nat) (x : Row) : Bool :=
  match mode with
  | .pairs => (List.range (m+1)).all fun i =>
      !(x ((panel p).tap (3*i+1)+t)) && !(x ((panel p).tap (3*i+2)+t))
  | other => reads x t (cost other p m)

def select (p : CTS.Program) (t : Nat) : Option Nat :=
  let e := epoch p t
  let h := offer p e
  if h.isSome ∧ t=P p*phase e h then count p e else none

def detect (mode : Mode) (p : CTS.Program) (cap t : Nat) (x : Row) :=
  match select p t with
  | none => false
  | some m => decide (cost mode p m≤cap) && inspect mode p m t x

variable {p : CTS.Program} {w : Word} {e t m : Nat}

theorem selected (p : CTS.Program) (t m : Nat) :
    select p t=some m ↔ ∃e,t=date p e ∧ valid p e ∧ possible p e ∧ (initial p e).length=m := by
  have h : (TrackFlag.Walk.request p (epoch p t)).isSome=true ↔ valid p (epoch p t) := by
    unfold TrackFlag.Walk.request
    split <;> simp_all
  simp only [select,TrackFlag.Walk.offerCorrect,h,date]
  constructor
  · intro r
    split at r
    · rename_i g
      rw [countCorrect g.1] at r
      split at r
      · rename_i a
        exact ⟨_,g.2,g.1,a,Option.some.inj r⟩
      contradiction
    contradiction
  rintro ⟨e,rfl,a,b,rfl⟩
  rw [show epoch p (P p*phase e (TrackFlag.Walk.request p e))=e from current p e,if_pos ⟨a,rfl⟩,countCorrect a,if_pos b]

theorem inspectCorrect (mode : Mode) (a : valid p e) (b : possible p e) :
    inspect mode p (initial p e).length (date p e) (run ((Queue.code p).row w) (date p e))=true ↔
      wins p w e := by
  have y := Nat.le_of_lt (narrowBound p e)
  have u := directBound a
  cases mode with
  | interval =>
    have k : cost .interval p (initial p e).length=direct p e := (directSize ..).symm
    rw [inspect,k,←band a y u]
    exact (and_iff_right b).symm
    intro r;contradiction
  | calibrated =>
    rw [inspect,←band a (Nat.le_refl _) (Nat.le_trans y u)]
    exact (and_iff_right b).symm
    intro r;contradiction
  | pairs =>
    rw [←twoPerDigit a,and_iff_right b]
    simp only [inspect,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.not_eq_true',
      pairCheck,Ruler.frame,Nat.lt_succ_iff]

theorem atRow (mode : Mode) (p : CTS.Program) (w : Word) (cap t : Nat) :
    detect mode p cap t (run ((Queue.code p).row w) t)=true ↔
      ∃e,t=date p e ∧ valid p e ∧ wins p w e ∧ cost mode p w.length≤cap := by
  constructor
  · intro g
    unfold detect at g
    split at g
    · contradiction
    rename_i m s
    obtain ⟨e,rfl,a,b,rfl⟩ := (selected ..).mp s
    rw [Bool.and_eq_true,decide_eq_true_eq,inspectCorrect mode a b] at g
    have h := ((expected ..).mp g.2).2
    exact ⟨e,rfl,a,g.2,by rw [←h];exact g.1⟩
  rintro ⟨e,rfl,a,b,k⟩
  obtain ⟨h,y⟩ := (expected ..).mp b
  have s := (selected p (date p e) (initial p e).length).mpr ⟨e,rfl,a,h,rfl⟩
  simp only [detect,s,Bool.and_eq_true,decide_eq_true_eq,inspectCorrect mode a h]
  exact ⟨by rwa [y],b⟩

end Rule30.TrackPairRead.Snapshot
