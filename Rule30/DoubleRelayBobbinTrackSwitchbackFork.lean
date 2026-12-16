import Rule30.DoubleRelayBobbinTrackSwitchbackStart

/-! One bit of internal memory picks one of two unguarded physical
questions. A pair of pulses identifies the next question in advance.
A silent command can preserve this choice across arbitrarily long waits. -/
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

inductive Op where
  | prepare | first | swap | second | save | hold

def program : Op → TagRelay.Sixteen.Switch.Program
  | .prepare => [.spin 13]
  | .first => [.wide false,.spin 10]
  | .swap => [.spin 2,.key false,.spin 8]
  | .second => [.wide false,.spin 26]
  | .save => [.spin 5,.key false,.spin 1,.key true,.spin 4,.key true,.spin 5,.key true,.spin 4]
  | .hold => [.spin 6,.key true]

def cost : Op → Nat
  | .prepare => 18963
  | .first => 20954
  | .swap => 20833
  | .second => 22122
  | .save => 27757
  | .hold => 20541

def gap : Op → Nat
  | .prepare => 1477
  | .first => 1636
  | .swap => 1627
  | .second => 1732
  | .save => 2185
  | .hold => 1603

def tape (o : Op) (y : Row) := Bridge.drive (program o) y
def act (o : Op) (i : Nibble) := Bridge.station (program o) i

def saved (b : Bool) : Nibble := if b then 3 else 0
def early (b : Bool) : Nibble := if b then 5 else 6
def late (b : Bool) : Nibble := if b then 6 else 5
def site (b : Bool) : Int := if b then 224 else 202
def due (b : Bool) : Nat := if b then 95868 else 95846
def branch (b v : Bool) : Nibble := if b then branch6 v else branch5 v
def sense (x : Row) (b : Bool) := run x (due b) (site b)
def pair (b : Bool) (t : Nat) : Prop :=
  if b then t=21072 ∨ t=42026 else t=62859 ∨ t=84981

theorem geometry (o : Op) :
    Bridge.gap (program o)=gap o ∧ Bridge.date (program o)=cost o := by
  cases o <;> exact ⟨rfl,rfl⟩

theorem steps (b : Bool) :
    act .prepare (saved b)=early b ∧
    act .first (early b)=early b ∧ act .swap (early b)=late b ∧
    act .second (late b)=late b ∧
    (∀v,act .save (branch b v)=saved v) ∧ act .hold (saved b)=saved (!b) := by
  decide +revert +kernel

theorem applied {o : Op} (a : Ready x (tape o y) i) : Ready (run x (cost o)) y (act o i) := by
  have p := Bridge.send (program o) a
  rwa [(geometry o).2] at p

theorem frame {o : Op} (a : Ready x (tape o y) i) : Frame 17 x (cost o) i := by
  rw [tape,Bridge.drive,Cross.issue,(geometry o).1] at a
  exact Beacon.Long.standard a (by cases o <;> decide) (by cases o <;> decide)
    (by cases o <;> decide) (by cases o <;> decide)

theorem same (o : Op) {j : Int} (l : j<0) (q : ∀k : Int,j+↑(cost o)≤k → k<0 → x k=y k) :
    tape o x j=tape o y j := by
  apply Bridge.same _ l
  rwa [(geometry o).2]

def sample (x : Row) (b : Bool) := run x (if b then 12996 else 12974) (site b)

theorem gate (a : Ready x (ForwardLoom.B75.Diagonal.issue y) (late b)) :
    Ready (run x 13570) y (branch b (sample x b)) := by
  have p := ForwardLoom.B75.Diagonal.returned a (by unfold ForwardLoom.B75.Diagonal.accepts; cases b <;> decide)
  have r : ∀a v,ForwardLoom.B75.Diagonal.result (late a) v=branch a v := by decide +kernel
  have z : ForwardLoom.B75.Diagonal.read x (late b)=sample x b := by
    rw [ForwardLoom.B75.Diagonal.read,ForwardLoom.B75.Diagonal.bit,sample]
    congr 2
    · cases b <;> decide
    · cases b <;> decide
  rwa [r,z] at p

theorem gateFrame (a : Ready x (ForwardLoom.B75.Diagonal.issue y) i) : Frame 17 x 13570 i := by
  rw [ForwardLoom.B75.Diagonal.issue] at a
  exact Beacon.Long.standard a (by decide) (by decide) (by decide) (by decide)

end Rule30.TrackChime.Switchback.Fork
