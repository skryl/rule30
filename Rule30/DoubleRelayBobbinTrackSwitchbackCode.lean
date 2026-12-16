import Rule30.ForwardLoomB75DiagonalGate
import Rule30.TagRelayApexBeaconLongTable

/-! A stationary one-bit receiver. Every command starts with the same physical
gate. A short bridge chooses what follows a bypass on a low or high.
All nine tables have identical costs and detector geometry. -/
namespace Rule30.TrackChime.Switchback
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000

inductive State where
  | ask | quiet | ring
  deriving DecidableEq, Repr

def label : State → Nibble
  | .ask => 6
  | .quiet => 8
  | .ring => 4

def answer (b : Bool) : State := if b then .ring else .quiet

def next (low high : State) (s : State) (b : Bool) : State :=
  match s with
  | .ask => answer b
  | .quiet => low
  | .ring => high

def script : State → State → TagRelay.Sixteen.Switch.Program
  | .ring,.ring => [.key false,.spin 1,.key false,.spin 1,.key true,.spin 3,.key true,.spin 3,.key false,.spin 11]
  | .ring,.ask => [.key true,.key true,.spin 13,.key true,.spin 2,.key false,.key true,.spin 4]
  | .ring,.quiet => [.spin 1,.key true,.key true,.spin 11,.key true,.key true,.spin 4,.key true,.spin 3]
  | .ask,.ring => [.key false,.spin 1,.key false,.spin 1,.key true,.spin 8,.key true,.spin 3,.key false,.spin 6]
  | .ask,.ask => [.spin 1,.key false,.spin 9,.key true,.key true,.spin 6,.key false,.spin 3,.key true]
  | .ask,.quiet => [.key false,.spin 5,.key true,.spin 2,.key true,.spin 9,.key true,.spin 3,.key false]
  | .quiet,.ring => [.spin 2,.key false,.spin 4,.key true,.key false,.spin 1,.key false,.spin 9,.key true,.spin 3]
  | .quiet,.ask => [.key true,.key false,.spin 5,.key false,.spin 3,.key true,.spin 8,.key true,.spin 3]
  | .quiet,.quiet => [.spin 4,.key true,.spin 8,.key true,.spin 3,.key true,.spin 1,.key true,.key true,.spin 3]

def period := 43416
def gate (low high : State) (y : Row) := Bridge.drive (script low high) y
def slot (low high : State) (y : Row) := ForwardLoom.B75.Diagonal.issue (gate low high y)
def bit (x : Row) := run x 12996 224
def mark := test 17

theorem geometry (l h : State) :
    Bridge.gap (script l h)=2353 ∧ Bridge.date (script l h)=29846 := by
  cases l <;> cases h <;> exact ⟨rfl,rfl⟩

theorem decode (l h : State) (s : State) (b : Bool) :
    Bridge.station (script l h) (ForwardLoom.B75.Diagonal.result (label s) b)=label (next l h s b) := by
  cases l <;> cases h <;> cases s <;> cases b <;> decide +kernel

theorem flag (s : State) (b : Bool) : ForwardLoom.B75.Diagonal.result (label s) b=5 ↔ s=.ring := by
  cases s <;> cases b <;> decide

theorem uses (l h s : State) (x : Row) :
    next l h s (ForwardLoom.B75.Diagonal.read x (label s))=next l h s (bit x) := by
  cases s with
  | quiet => simp only [next]
  | ring => simp only [next]
  | ask =>
    have a : ForwardLoom.B75.Diagonal.offset (label .ask)=24 := by decide
    rw [ForwardLoom.B75.Diagonal.read,a,ForwardLoom.B75.Diagonal.bit,bit]
    rfl

theorem service (s : State) : ForwardLoom.B75.Diagonal.accepts (label s) := by
  unfold ForwardLoom.B75.Diagonal.accepts
  cases s <;> decide

variable {l h s : State} {x y : Row} {i : Nibble}

theorem slotSame (l h : State) {j : Int} (a : j<0)
    (g : ∀k : Int,j+43416≤k → k<0 → x k=y k) :
    slot l h x j=slot l h y j := by
  apply ForwardLoom.B75.Diagonal.same a
  intro u p q
  apply Bridge.same (script l h) q
  intro v b c
  rw [(geometry l h).2] at b
  exact g _ (by omega) c

theorem bridge (f : Ready x (gate l h y) i) :
    Ready (run x 29846) y (Bridge.station (script l h) i) := by
  have q := Bridge.send (script l h) f
  rwa [(geometry l h).2] at q

theorem physical (g : Ready x (slot l h y) (label s)) :
    Ready (run x 43416) y (label (next l h s (bit x))) := by
  have z := bridge (l:=l) (h:=h) (y:=y) (ForwardLoom.B75.Diagonal.returned g (service s))
  rw [←run_add,decode,uses] at z
  exact z

theorem face (g : Ready x (slot l h y) i) : Beacon.Long.Frame 17 x 13570 i := by
  rw [slot,ForwardLoom.B75.Diagonal.issue] at g
  exact Beacon.Long.standard g (by decide) (by decide) (by decide) (by decide)

theorem tail (g : Ready x (gate l h y) i) : Beacon.Long.Frame 17 x 29846 i := by
  rw [gate,Bridge.drive,Cross.issue,(geometry l h).1] at g
  exact Beacon.Long.standard g (by decide) (by decide) (by decide) (by decide)

end Rule30.TrackChime.Switchback
