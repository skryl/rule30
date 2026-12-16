import Rule30.PentaTollEastTurn
import Rule30.PentaTollDevice

namespace Rule30.Penta.Toll.East
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

/-! Mix standard and open receivers freely in the same
western program. The first k controls fix the next 69537k sites. -/

open HiddenTile.Holly.Home (rail date batchSame outgoing Launch cold)
open Routing.Op (Pins)
open Fir (view)

theorem armSame {x y : Row} {i : Int} (n : Nat)
    (h : ∀k,i+833+9*↑n≤k → k<0 → x k=y k) :
    arm n x i=arm n y i := by
  rw [arm,arm]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro j p _
    rw [target,target,view,view,panel,panel]
    split
    · rw [bottom,bottom]
      apply Birch.sameUnder _ _ _ _ (by omega)
      intro t b c
      rw [view,view]
      apply h _ (by unfold rail at b;omega) (by omega)
    rfl
  rfl

variable {direct : Bool}

theorem launchSame {x y : Row} {j : Int} (l : j<0)
    (h : ∀a,j+54527≤a → a<0 → x a=y a) : flight direct x j=flight direct y j := by
  rw [flight,flight,Launch,Launch]
  apply batchSame Holly.Home.send outgoing l
  intro a b _
  change j+19*↑(25:Nat)≤a at b
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t u _
    rw [view,view]
    apply armSame 5752
    intro s q r
    apply batchSame (paths direct) (protectedKeys direct) r
    intro c d e
    rw [count] at d
    exact h c (by omega) e
  rfl

theorem supplyPins {x y : Row} {n : Nat} (q : Slot) (g : Pins x n y) :
    Pins (circuit direct q x) (69537+n) (circuit direct q y) := by
  have z : Pins (flight direct x) (54527+n) (flight direct y) := by
    intro j l u
    exact launchSame u (fun i a b => g i (by omega) b)
  rw [show 69537+n=14912+(98+(54527+n)) by omega]
  exact q.guard (gatePins z)

structure Card where
  slot : Slot
  action : State → State
  works : ∀a,Carries slot a (action a)
  listen : Bool
  direct : Bool

def ofDevice (d : Two.Feedback.Five.Device) (h : d.cost=779) (listen direct : Bool) : Card :=
  ⟨device d h,d.action,deviceCarries d h,listen,direct⟩

def load (p : Card) := if p.listen then circuit p.direct p.slot else Toll.circuit p.slot
def update (p : Card) (a : State) (x : Row) :=
  if p.listen then output p.direct (p.action a) (pin x) else p.action a

theorem application {x y : Row} {p : Card} {a : State} (h : Held x (load p y) a) :
    Held (run x Holly.Home.period) y (update p a x) := by
  rw [load] at h
  rw [update]
  split <;> rename_i z
  · rw [if_pos z] at h;exact round (p.works a) h
  rw [if_neg z] at h;exact Carries.round (p.works a) h

theorem same {x y : Row} {n : Nat} (p : Card) (g : Pins x n y) :
    Pins (load p x) (69537+n) (load p y) := by
  rw [load]
  split
  · exact supplyPins _ g
  exact Toll.same _ g

end Rule30.Penta.Toll.East
