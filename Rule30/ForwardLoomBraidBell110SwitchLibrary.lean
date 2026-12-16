import Rule30.ForwardLoomBraidBell110SwitchAlarm

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Switch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap stage allowed)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

/-! Compile each four-state map fixing the alarm state into
five physical laps. Reaching the alarm during a block cannot
be hidden by a later command. -/

def number : Phase → Nat
  | .high => 0
  | .rise => 1
  | .middle => 2
  | .low => 3

def table : List Nat :=
  [1683,73,13,38,1836,1821,986,361,336,39,42,7,961,14,2,17,
   367,364,197,72,1822,573,113,572,322,539,542,107,357,114,22,117,
   67,64,211,12,1611,567,2711,112,8,108,1058,63,1,21,1586,292,
   192,71,11,86,362,571,111,586,0,4,317,1461,3,23,58,433]

def key (m : Map) (j : Nat) : Cmd :=
  let digit := number (m .high)+4*number (m .middle)+16*number (m .low)
  let code := table[digit]?.getD 0
  [.hold,.flip,.turn,.merge,.trip][code/5^j%5]?.getD .hold

def applyKey (m : Map) (s : Phase) : Nat → Phase
  | 0 => s
  | j+1 => move (key m j) (applyKey m s j)
def maps (p : Nat → Map) : Feed := fun i => key (p (i/5)) (i%5)
def slot (p : Nat → Map) (s : Phase) : Nat → Phase
  | 0 => s
  | k+1 => p k (slot p s k)

def listed (a b c : Phase) : Map
  | .high => a
  | .rise => .rise
  | .middle => b
  | .low => c

set_option maxHeartbeats 6000000

theorem checked (a b c s : Phase) :
    applyKey (listed a b c) s 5=listed a b c s := by
  cases a <;> cases b <;> cases c <;> cases s <;> decide +kernel

theorem correct (m : Map) (g : m .rise=.rise) (s : Phase) : applyKey m s 5=m s := by
  have e : m=listed (m .high) (m .middle) (m .low) := by
    funext a
    cases a <;> first | rfl | exact g
  conv => lhs;rw [e]
  rw [checked,←e]

variable {p : Nat → Map} {f : Feed} {s : Phase}

theorem halfway (p : Nat → Map) (s : Phase) (k j : Nat) (l : j≤5) :
    state (maps p) s (5*k+j)=applyKey (p k) (state (maps p) s (5*k)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [←Nat.add_assoc,state,applyKey,ih (by omega)]
    have e : maps p (5*k+j)=key (p k) j := by
      rw [maps,show (5*k+j)/5=k by omega,show (5*k+j)%5=j by omega]
    rw [e]

theorem compiled (g : ∀k,p k .rise=.rise) (s : Phase) (k : Nat) :
    state (maps p) s (5*k)=slot p s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,halfway _ _ k 5 (by decide),correct _ (g k),ih,slot]

theorem persistent {k : Nat} (h : state f s k=.rise) (r : Nat) :
    state f s (k+r)=.rise := by
  induction r with
  | zero => exact h
  | succ r ih => rw [←Nat.add_assoc,state,ih,sink]

theorem recognizes (g : ∀k,p k .rise=.rise) (s : Phase) (east : Row) :
    Cert.detector.eventually (board (maps p) s east) ↔ ∃k,slot p s k=.rise := by
  rw [eventual]
  constructor
  · rintro ⟨k,u⟩
    refine ⟨k,?_⟩
    rw [←compiled g,show 5*k=k+4*k by omega]
    exact persistent u _
  rintro ⟨k,u⟩
  exact ⟨5*k,(compiled g s k).trans u⟩

theorem repeats {n r : Nat} (l : 0<r) (g : ∀i,n≤i → p (i+r)=p i) :
    Repeats (maps p) (5*n) (5*r) := by
  refine ⟨by omega,?_⟩
  intro i b
  rw [maps,maps,show (i+5*r)/5=i/5+r by omega,g _ (by omega),
    show (i+5*r)%5=i%5 by omega]

end Rule30.ForwardLoom.Braid.Bell110Dock.Switch
