import Rule30.QueueDialKiteTiming

/-! The stationary receiver runs one virtual step per six physical
ticks after startup. A 1/7 marker launched on tick zero is caught
by a 1/6 chase. All later wall motions use the six-tick cadence. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
open Pulse (Word)
open Ruler (frame)
local notation "line" => Beacon.code.row
set_option Elab.async false
set_option maxRecDepth 4800
set_option maxHeartbeats 650000

open Beacon (Wall)

def stride (t : Nat) := (t+6)/7
def chase (t : Nat) := t/6

def launch (d : Nat) (q : Wall) :=
  stride (d+6*q.dist)=chase (6*q.dist) ∧
  (∀u<6*q.dist,chase u<stride (d+u)) ∧ q.placed=d+q.dist

theorem caught (d : Nat) (q : Wall) : launch d q ↔ Beacon.armed d q := by
  rw [Beacon.armed,Beacon.equal]
  rcases q with ⟨a,b⟩
  simp only [launch,chase,stride,Wall.mk.injEq]
  constructor
  · rintro ⟨e,f,g⟩
    by_cases h : 6*d<6*a
    · have := f _ h;omega
    omega
  exact fun h => ⟨by omega,fun k l => by omega,by omega⟩

def quick (k : Nat) := (4*k+14)/15
def slow (k : Nat) := (k+3)/4

theorem speed (k : Nat) :
    stride (k+1)≤stride k+1 ∧ stride k≤stride (k+1) ∧
    chase (k+1)≤chase k+1 ∧ chase k≤chase (k+1) ∧
    quick (k+1)≤quick k+1 ∧ quick k≤quick (k+1) ∧
    slow (k+1)≤slow k+1 ∧ slow k≤slow (k+1) := by
  unfold stride chase quick slow;omega

theorem repeatGaits (k : Nat) :
    stride (k+7)=stride k+1 ∧ chase (k+6)=chase k+1 ∧
    quick (k+15)=quick k+4 ∧ slow (k+4)=slow k+1 := by
  unfold stride chase quick slow;omega

def motion (b : Bool) := if b then quick else slow

theorem formed (s h : Nat) (b : Bool) (q : Wall) :
    Beacon.form (motion b) s (h*Pin.price b) q ↔
      q=⟨h*8,s+h*Pin.price b+h*8⟩ := by
  rcases q with ⟨a,z⟩
  cases b <;> simp only [Beacon.form,motion,Pin.price,Bool.false_eq_true,if_false,if_true,
    slow,quick,Bool.toNat_false,Bool.toNat_true,Wall.mk.injEq] <;> constructor
  · rintro ⟨e,f,g⟩
    by_cases l : h*8<a
    · have := f _ l;omega
    omega
  · exact fun h => ⟨by omega,fun k l => by omega,by omega⟩
  · rintro ⟨e,f,g⟩
    by_cases l : h*8<a
    · have := f _ l;omega
    omega
  exact fun h => ⟨by omega,fun k l => by omega,by omega⟩

def pop (a : Wall) (s : Nat) (b : Bool) (u : Nat) (q : Wall) :=
  Beacon.laps a s (if b then 11 else 12) u ∧ Beacon.form (motion b) s u q

theorem popped (a : Wall) (s : Nat) (b : Bool) (u : Nat) (q : Wall) (g : a.active s) :
    pop a s b u q ↔
      Gauge.laps a.dist (Pin.price b) u ∧ q=⟨a.dist*8,s+u+a.dist*8⟩ := by
  have h : a.width*(if b then 11 else 12)=a.dist*Pin.price b := by
    cases b <;> simp [Beacon.Wall.width,Pin.price] <;> omega
  rw [pop,Beacon.measured _ _ _ _ g,h,Gauge.measured]
  exact and_congr_right fun e => by rw [e,formed]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
