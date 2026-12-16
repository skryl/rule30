import Rule30.TrackChimeFrostFlightGaugeFlatClock

namespace Rule30.TrackChime.Frost.Flight.Gauge.Flat
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

/-! Command and null detection from one diagonal. A visible
change, in either direction, is the null command. -/

def read (x : Row) (e : Int) (d s : Nat) : Option Bool :=
  if (List.range (span d+1)).all (fun u => cell x e (s+u) d == cell x e s d)
  then some (!cell x e s d) else none

theorem code (x : Row) (e : Int) (d s : Nat) (b : Bool) :
    read x e d s=some b ↔ Stable x e d s ∧ cell x e s d=(!b) := by
  simp only [read,List.all_eq_true,List.mem_range,beq_iff_eq,Nat.lt_succ_iff]
  split
  · next h =>
      rw [and_iff_right (show Stable x e d s from h)]
      cases b <;> cases cell x e s d <;> decide
  next h => simp [Stable,h]

theorem missing (x : Row) (e : Int) (d s : Nat) :
    read x e d s=none ↔ ¬Stable x e d s := by
  simp only [read,List.all_eq_true,List.mem_range,beq_iff_eq,Nat.lt_succ_iff]
  split <;> simp_all [Stable]

theorem quiet (w : Word) (i t : Nat) :
    Stable (Ribbon.row w) (Ribbon.edge w) (Ribbon.depth i) t ↔
    Split.Quiet (Ribbon.row w) (Ribbon.edge w) (taps (3*i+1)) t :=
  reset _ _ _ (by omega)

theorem decode {w u : Word} {i n : Nat} (g : Online.At w i u n) :
    read (Ribbon.row w) (Ribbon.edge w) (Ribbon.depth i) (Arm w i n)=u.head? := by
  cases u with
  | nil =>
    rw [List.head?_nil,missing,Ribbon.depth,clear _ _ _ (away (3*i+1) (by omega))]
    intro h
    have z := h _ (Split.order i).1 (Split.order i).2
    rw [(Split.stop g).mpr rfl] at z
    contradiction
  | cons b u =>
    rw [List.head?_cons,code,quiet]
    exact ⟨Split.lower g,Split.head g⟩

theorem returns (w : Word) (r s k t : Nat) (h : 1≤r)
    (a : Stable (Ribbon.row w) (Ribbon.edge w) (singleton.distance r) s) :
    Split.Hits (Stable (Ribbon.row w) (Ribbon.edge w) (singleton.distance r)) s k t ↔
      t=s+k*2^r := by
  have eq : Stable (Ribbon.row w) (Ribbon.edge w) (singleton.distance r)=
      Split.Quiet (Ribbon.row w) (Ribbon.edge w) (taps r) :=
    funext fun y => propext (reset w r y h)
  rw [eq,Split.quietHits ((reset w r s h).mp a)]

theorem beforeNext (i : Nat) : span (Ribbon.depth i)<2*unitAt i := by
  rw [Ribbon.depth,unitAt,Nat.mul_comm 2,←Nat.pow_succ]
  exact disjoint _ (by omega)

end Rule30.TrackChime.Frost.Flight.Gauge.Flat
