import Rule30.DoubleRelayBobbinTrackSwitchbackForkInput

/-! A single fixed western half-line for any prescribed sequence of
wait counts. No bit of the control is computed from the answers. -/
namespace Rule30.TrackChime.Switchback.Fork
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}

abbrev Waits := Nat → Nat
def pause : Nat → Row → Row
  | 0,y => y
  | n+1,y => tape .hold (tape .hold (pause n y))

theorem pauseSame (n : Nat) {j : Int} (l : j<0)
    (q : ∀k : Int,j+41082*↑n≤k → k<0 → x k=y k) :
    pause n x j=pause n y j := by
  induction n generalizing j with
  | zero => exact q _ (by omega) l
  | succ n ih =>
    apply same _ l
    intro r p z
    apply same _ z
    intro t u v
    apply ih v
    intro k a e
    simp only [cost] at p u
    exact q _ (by omega) e

theorem hold (a : Ready x (pause n y) (saved b)) :
    Ready (run x (41082*n)) y (saved b) := by
  induction n generalizing x with
  | zero => exact a
  | succ n ih =>
    have q := applied (o:=.hold) a
    rw [(steps b).2.2.2.2.2] at q
    have r := applied (o:=.hold) q
    rw [(steps (!b)).2.2.2.2.2,Bool.not_not,←run_add] at r
    rw [Nat.mul_succ,Nat.add_comm,run_add]
    exact ih r

theorem silent (a : Ready x (pause n y) (saved b)) (z : Blank (run x (41082*n))) :
    Clip x (41082*n) (fun _=>False) := by
  induction n generalizing x with
  | zero => exact ⟨z,fun _ _ _ h=>False.elim (by omega)⟩
  | succ n ih =>
    have q := applied (o:=.hold) a
    rw [(steps b).2.2.2.2.2] at q
    have r := applied (o:=.hold) q
    rw [(steps (!b)).2.2.2.2.2,Bool.not_not,←run_add] at r
    rw [Nat.mul_succ,Nat.add_comm,run_add] at z
    rw [Nat.mul_succ,Nat.add_comm]
    have h := (single (frame (o:=.hold) a)).append (single (frame q))
    apply (h.append (ih r z)).rename
    intro t _
    have e : saved b≠5 := by cases b <;> decide
    have f : saved (!b)≠5 := by cases b <;> decide
    simp [glue,e,f]

def block (w : Waits) (i : Nat) (y : Row) := pause (w i) (body y)
def spanOf (w : Waits) (i : Nat) := 41082*w i+124199

theorem blockSame (w : Waits) (i : Nat) {j : Int} (l : j<0)
    (q : ∀k : Int,j+↑(spanOf w i)≤k → k<0 → x k=y k) :
    block w i x j=block w i y j := by
  apply pauseSame _ l
  intro r p z
  apply bodySame z
  intro k a e
  exact q _ (by unfold spanOf;omega) e

def layers (w : Waits) (i : Nat) : Nat → Row
  | 0 => fun _=>false
  | n+1 => block w i (layers w (i+1) n)
termination_by n => n

def wire (w : Waits) (i : Nat) : Row := fun j =>
  if j<0 then layers w i ((-j).toNat/124199+1) j else false

theorem stable (w : Waits) (i n m : Nat) (j : Int) (l : j<0)
    (e : -j≤124199*↑n) (f : -j≤124199*↑m) :
    layers w i n j=layers w i m j := by
  induction n generalizing i m j with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [layers,layers]
      apply blockSame _ _ l
      intro r p z
      unfold spanOf at p
      exact ih _ _ _ z (by omega) (by omega)

theorem installed (w : Waits) (i : Nat) :
    LeftEq (wire w i) (block w i (wire w (i+1))) := by
  intro j l
  rw [wire,if_pos l,layers]
  apply blockSame _ _ l
  intro r p z
  unfold spanOf at p
  rw [wire,if_pos z]
  exact stable _ _ _ _ _ z (by omega) (by omega)

def Service (w : Waits) (i : Nat) (x : Row) (b : Bool) := Ready x (wire w i) (saved b)
def Open (w : Waits) (i : Nat) (x : Row) (b : Bool) := At x b (wire w i)
def query (w : Waits) (i : Nat) (b : Bool) := 41082*w i+due b

variable {w : Waits} {j : Nat}

theorem service (a : Service w j x b) :
    Ready x (pause (w j) (body (wire w (j+1)))) (saved b) :=
  ⟨a.base.trans (installed _ _),a.word⟩

theorem arrival (a : Service w j x b) :
    Ready (run x (41082*w j)) (body (wire w (j+1))) (saved b) := hold (service a)

theorem openPin (a : Service w j x b) :
    Open w (j+1) (run x (query w j b)) b := by
  rw [query,run_add]
  exact openAt (arrival a)

theorem next (a : Service w j x b) :
    Service w (j+1) (run x (spanOf w j)) (run x (query w j b) (site b)) := by
  rw [spanOf,query,run_add,run_add]
  exact (round (arrival a)).1

theorem blockClip (a : Service w j x b) :
    Clip x (spanOf w j) (fun t=>41082*w j≤t ∧ pair b (t-41082*w j)) := by
  have u := (round (arrival a)).2.1
  apply ((silent (service a) u.1).append u).rename
  intro t _
  unfold glue
  split
  next e => simp [Nat.not_le.mpr e]
  next e => simp [Nat.le_of_not_lt e]

theorem idle (a : Service w j x b) (d : Bool) {t : Nat} (l : t<spanOf w j) :
    mark d x t ↔ 41082*w j≤t ∧ pair b (t-41082*w j) :=
  (blockClip a).2 (blockClip (next a)).1 d t l

theorem opened (a : Open w j x b) :
    Service w j (run x (left b+27757)) (x (site b)) := write a

end Rule30.TrackChime.Switchback.Fork
