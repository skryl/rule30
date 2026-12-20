import Rule30.LampStopBorrowToggleContactStrideEdit
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardScale

/-!
The sparse receiver is already present in Guard.entry. All the
ports below are the same absolute row at later dates, each viewed
at displacement 96 times the selected number of timing units.
No subsequent change of coordinates is part of the evolution.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Stride
open Ruler (frame)
open LampStop.Borrow.Toggle
open HiddenTile.Relay (put)
open Zero (Pending)
open Bank (Boot)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8500

def atCut (x : Row) (r N k : Nat) := frame (Rule30.run x r) (stepTime N k)
def modified (x : Row) (r N i : Nat) (b : Bool) :=
  put (Rule30.run x (r+stepTime N i)) (7+↑(stepTime N i)) b

def Snapshot (w y : Row) (N : Nat) (b : Bool) :=
  w 7=b ∧ Window w (Contact.launch y) 7 N

structure Rig (x y : Row) (r N n : Nat) (v : Bool) : Prop where
  initial : Contact.Landed x y (decide (n=0) && !v) r
  openPort : ∃z j, Ready z j (stride N*n) v false ∧
    Rule30.run x r=view (frame z 42) (j-200)

variable {x y : Row} {n k N r i T L : Nat} {j : Int} {v b : Bool} {w : ListOf}

theorem prepared (h : Pending x j (T+wait (stride N*n) v) true) (a : 12∣T) (y : Row) :
    Rig (entry x y j T) y (date T) N n v := by
  have s : 0<stride N := Nat.two_pow_pos _
  have t := land h a y
  rw [show decide (stride N*n=0)=decide (n=0) by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Nat.mul_eq_zero]
    omega] at t
  let u := edge j T
  let z := Port.mount (line x j (length T)) (receiver u y) u (nominal T)
  obtain ⟨q,g⟩ := launched (continued h a) (by unfold nominal;omega) (Port.target u (receiver u y))
  change Below (frame z (nominal T)) (Drive.target (Port.target u (receiver u y)) u) (u-24) at g
  have p : Below (frame (frame z (nominal T)) 102) (Port.target u (receiver u y)) (u-144) := by
    apply Zero.restored (c:=clock)
    · intro i l
      rw [g _ (by omega),
        Drive.target,if_pos l]
    exact fun i l => q.drive (by unfold poll;omega)
  refine ⟨t,frame (frame z (nominal T)) 102,u,prepare q (fun _ _ => rfl) ?_,?_⟩
  · intro i l
    rw [p _ (by omega),Port.target,if_neg (by omega),show (u-193+↑i-(u-193)).toNat=i by omega]
    rfl
  rw [←Ruler.add,←Ruler.add,show nominal T+(102+42)=date T by rfl]
  change Rule30.run (view z (u-193-7+↑(date T))) _=_
  funext i
  have e := congrFun (focus z (u-193-7+↑(date T)) (date T)) (i-↑(date T))
  rw [frame,Int.sub_add_cancel,view,show u-193-7+↑(date T)+(i-↑(date T))=
    u-200+i by omega] at e
  exact e

theorem loaded (h : Boot x T L b) (d : 0≤count w b) (y : Row) (N : Nat) :
    Rig (scaled x y T w (stride N)) y (date (epoch T (stride N) w.length))
      N (count w b).toNat (Meter.value w b) := by
  obtain ⟨a,q⟩ := across h (stride N) w d
  exact prepared (Zero.pending q) a _

theorem Rig.visit (h : Rig x y r N n v) (l : k≤n) :
    Snapshot (atCut x r N k) y N (decide (k=n) && !v) := by
  obtain ⟨z,j,g,e⟩ := h.openPort
  obtain ⟨a,q⟩ := g.visit l
  rw [atCut,e,focus]
  constructor
  · rw [view,show j-200+7=j-193 by omega,a,output,Bool.false_xor]
  intro p s u
  rw [view,q _ (by omega) (by omega),←h.initial.west p u,e,view]

theorem Rig.rewrite (h : Rig x y r N n v) (l : i<n) (d : Bool) (u : i+k≤n) :
    Snapshot (view (frame (modified x r N i d) (stepTime N k)) (stepTime N i))
      y N (output d (decide (i+k=n)) v) := by
  obtain ⟨z,j,g,e⟩ := h.openPort
  obtain ⟨a,q⟩ := g.changed l d u
  have p : view (modified x r N i d) (stepTime N i)=
      view (put (frame (frame z 42) (stepTime N i)) (j-193) d) (j-200) := by
    funext f
    rw [view,modified,view,put,put,run_add,e]
    by_cases q : f=7
    · rw [if_pos (by omega),if_pos (by omega)]
    rw [if_neg (by omega),if_neg (by omega)]
    rw [Int.add_comm _ f,←show frame (view (frame z 42) (j-200)) (stepTime N i) f=
      Rule30.run (view (frame z 42) (j-200)) (stepTime N i) (f+↑(stepTime N i)) from rfl,
      focus,view]
  rw [←focus,p,focus]
  constructor
  · rw [view,show j-200+7=j-193 by omega,a]
  intro t s f
  rw [view,q _ (by omega) (by omega),←h.initial.west t f,e,view]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Stride
