import Rule30.QueueVetoChorusDock

/-! A two-column finite observation independent of source, command,
retry and deadline. Early matches are excluded by the intact rhythm
and later false reports by the stored low branch. -/
namespace Rule30.QueueVeto.Chorus
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (Word line)
open TrackChime
open DoubleRelay.Bobbin.Track (Quiet.Beam)
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Ready)
open Quick.Seven.Library.Steer.Back (forward predecessor repair restore)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1700000

def matchAt (x : Row) (dense : Bool) (t : Nat) :=
  run x t 281=true ∧ run x (t+11) 281=false ∧ test count dense x (t+11+lag)
def reports (x : Row) (dense : Bool) := ∃t,matchAt x dense t

structure Input (x : Row) (d : Nat) (P : Prop) : Prop extends ReadyAt x d where
  long : 11≤d
  high : Penta.Chorus.high d=true
  pulse : run x d 2=false ↔ P

variable {x : Row} {d : Nat} {P : Prop}

namespace Input

theorem edge (g : Input x d P) : run (install d x) d 281=false ↔ P := by
  rw [read g.toReadyAt (Nat.le_refl _),g.pulse]

theorem late (g : Input x d P) (dense : Bool) (t : Nat) :
    test count dense (install d x) (d+t+lag) ↔ P ∧ ∃ k,t=2097152*k := by
  rw [Nat.add_assoc,Beacon.Long.shift,storage (covered g.toReadyAt),g.edge]

theorem afterFlip (g : Input x d P) (dense : Bool) (t : Nat) :
    test count dense (changed (run (install d x) d)) (t+lag) ↔ ¬P ∧ ∃ k,t=2097152*k := by
  have s : Fits (changed (run (install d x) d)) := by
    intro i l
    rw [changed,if_neg (by omega),covered g.toReadyAt _ l]
  rw [storage s,changed,if_pos rfl,←g.edge]
  simp

theorem previous (g : Input x d P) : run (install d x) (d-11) 281=true := by
  have h := g.long
  rw [read g.toReadyAt (by omega),g.before _ (by omega),Penta.Chorus.high,←Column.Heartbeat.prior 0 h]
  exact g.high

theorem initial (g : Input x d P) (dense : Bool) :
    matchAt (install d x) dense (d-11) ↔ P := by
  have z := g.late dense 0
  rw [Nat.add_zero] at z
  rw [matchAt,Nat.sub_add_cancel g.long,g.previous,g.edge,z]
  exact ⟨fun a => a.2.1,fun a => ⟨rfl,a,a,0,rfl⟩⟩

theorem noEarly (g : Input x d P) (dense : Bool) (t : Nat) (l : t+11<d) :
    ¬matchAt (install d x) dense t := by
  rintro ⟨a,b,_⟩
  rw [read g.toReadyAt (by omega),g.before _ (by omega)] at a
  rw [read g.toReadyAt (by omega),g.before _ l,Penta.Chorus.high,Column.Heartbeat.cycle] at b
  exact Bool.noConfusion (a.symm.trans b)

theorem correct (g : Input x d P) (dense : Bool) : reports (install d x) dense ↔ P := by
  constructor
  · rintro ⟨t,h⟩
    by_cases p : t+11<d
    · exact False.elim (g.noEarly _ _ p h)
    have z := (g.late dense (t+11-d))
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt p)] at z
    exact (z.mp h.2.2).1
  intro p
  exact ⟨_,(g.initial dense).mpr p⟩

theorem never (g : Input x d P) (q : ¬P) (dense : Bool) (t : Nat) :
    ¬matchAt (install d x) dense t :=
  fun h => q ((g.correct dense).mp ⟨_,h⟩)

end Input

end Rule30.QueueVeto.Chorus
