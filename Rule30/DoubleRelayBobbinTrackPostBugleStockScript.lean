import Rule30.DoubleRelayBobbinTrackPostBugleFlightEdit
import Rule30.TagRelayApexBeaconTail
import Rule30.TagRelayApexSelvedgeCode

/-! A finite stream of physical KEEP/TOGGLE commands.
The last gate releases onto quiet stock, with no extra report. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Stock
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800
open Tocsin (pending update wait paused Uses compose plain sizeWait sizeGate)
open Beacon (found)
open Flight (marker report)

def command (b : Bool) : Order := ⟨0,b,true,false⟩

def script (c : Nat) : List Bool → Row
  | [] => Gate.target (Selvedge.finish c)
  | b::s => lay (command b) (script c s)

def accum (s : List Bool) (v : Bool) (n : Nat) :=
  (s.take n).foldl (fun a b => update b a) v

variable {x : Row} {v b : Bool} {s : List Bool} {c n : Nat}

theorem beginBlank (g : gate x (script c s) v) (l : c≤100) :
    Beacon.Blank (run x 482) := by
  cases s with
  | nil => exact (Beacon.ending (wide:=true) (start (y:=Selvedge.finish c) g) l).blank
  | cons b s => exact blank (d:=command b) (y:=script c s) g

theorem stop (g : gate x (script c []) v) (l : c≤100) (dense : Bool) (t : Nat) :
    ¬found true dense x t := by
  by_cases u : t<482
  · exact fun h => Beacon.gap h u (by change 482≤t+5218;omega)
      (fun j a b => by rw [run_add];exact beginBlank g l j a b)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 482≤t by omega)
  rw [Beacon.shift,Beacon.last (wide:=true) (start (y:=Selvedge.finish c) g) l]
  exact fun h => (show Gate.branch v≠5 by cases v <;> decide +kernel) h.1

theorem step (g : gate x (script c (b::s)) v) :
    gate (run x 138628) (script c s) (update b v) :=
  visit (y:=script c s) (d:=command b) g

theorem reached (g : gate x (script c s) v) (u : n≤s.length) :
    gate (run x (138628*n)) (script c (s.drop n)) (accum s v n) := by
  induction n generalizing s x v with
  | zero => exact g
  | succ n ih =>
    cases s with
    | nil => simp at u
    | cons b s =>
      rw [Nat.mul_succ,Nat.add_comm,run_add]
      exact ih (step g) (by simpa using u)

theorem final (g : gate x (script c s) v) :
    Armed (run x (138628*s.length+482)) (Selvedge.finish c) (Gate.branch (accum s v s.length)) := by
  have h := reached g (Nat.le_refl _)
  rw [List.drop_length,script] at h
  rw [run_add]
  exact start h

theorem mark (g : gate x (script c s) v) (u : n<s.length) : marker x (138628*n+482) := by
  rw [Flight.shifted]
  have h := reached g (Nat.le_of_lt u)
  obtain ⟨a,z,d⟩ : ∃a z,s.drop n=a::z := by
    cases w : s.drop n with
    | nil =>
      have q : (s.drop n).length=s.length-n := List.length_drop
      rw [w,List.length_nil] at q
      omega
    | cons b r => exact ⟨b,r,rfl⟩
  rw [d,script] at h
  have q := start (y:=path (command a) (script c z)) h
  have e := Flight.samples (y:=endTurn false a (script c z)) q
  rw [show (482:Nat)=482+0 from rfl,Flight.shifted]
  exact e

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Stock
