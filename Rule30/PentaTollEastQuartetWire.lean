import Rule30.PentaTollEastQuartetTurn

namespace Rule30.Penta.Toll.East.Quartet
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 650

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

theorem count : keys.length=9 := rfl

theorem launchSame {x y : Row} {j : Int} (l : j<0)
    (h : ∀a,j+54527≤a → a<0 → x a=y a) : flight x j=flight y j := by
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
    apply batchSame keys shield r
    intro c d e
    rw [count] at d
    exact h c (by omega) e
  rfl

theorem supplyPins {x y : Row} {n : Nat} (q : Slot) (g : Pins x n y) :
    Pins (circuit q x) (69537+n) (circuit q y) := by
  have z : Pins (flight x) (54527+n) (flight y) := by
    intro j l u
    exact launchSame u (fun i a b => g i (by omega) b)
  rw [show 69537+n=14912+(98+(54527+n)) by omega]
  exact q.guard (gatePins z)

/-! Every ordinary or binary Toll card is still available.
A missing card selects the four-way receiver. -/

abbrev Card := Option East.Card
def reset := device East.decoder East.cost

theorem erased (a : Register) : Carries reset a 2 := by
  have h : Carries reset a (East.decoder.action a) := deviceCarries East.decoder East.cost a
  rwa [East.erased] at h

def load : Card → Row → Row
  | none => circuit reset
  | some p => East.load p
def update : Card → Register → Row → Register
  | none, _, x => destination (sensor x)
  | some p, a, x => East.update p a x

theorem application {x y : Row} {p : Card} {a : Register} (h : Held x (load p y) a) :
    Held (run x Holly.Home.period) y (update p a x) := by
  cases p with
  | none => exact round (erased a) h
  | some p => exact East.application (p:=p) h

theorem same {x y : Row} {n : Nat} (p : Card) (g : Pins x n y) :
    Pins (load p x) (69537+n) (load p y) := by
  cases p with
  | none => exact supplyPins reset g
  | some p => exact East.same _ g

end Rule30.Penta.Toll.East.Quartet
