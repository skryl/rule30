import Rule30.BobbinRelayRailTwinStageAndCycle

/-!
On the original orbit the first contact is an AND. A series of scheduled
contacts then returns the nonzero status of the recirculating count.
Changing only the first contact at tick one selects every later return.
These dates grow exponentially and the contacts move.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.AndGate
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def room (k j r : Nat) := port k j (r+1)+1
def waitTicks (k j r : Nat) := date (room k j r) (spent k j r+1)
def clock (k j r : Nat) := 1+waitTicks k j r
def site (k j r : Nat) : Int := ↑(clock k j r)-↑(port k j r)

theorem space (k j r : Nat) :
    spent k j r+1+Signal.cost k j≤room k j r ∧ port k j r<room k j r ∧
    room k j r<room k j (r+1) := by
  have h : Signal.cost k j<Signal.span k j := by
    have := Zero.Cycle.bound k j
    unfold Signal.cost Signal.span;omega
  have u := Nat.mul_le_mul_right r (Nat.le_of_lt h)
  have l : Zero.cost k j<endPort k j := by
    have t := Zero.Cycle.bound k j
    unfold Zero.span at t
    unfold endPort;omega
  unfold room spent port
  rw [Nat.mul_succ (Signal.span k j) (r+1),Nat.mul_succ]
  omega

theorem ordered (k j r : Nat) : 1<clock k j r ∧ clock k j r<clock k j (r+1) := by
  have h := space k j r
  have f := Nat.lt_two_pow_self (n:=room k j r)
  refine ⟨by unfold clock waitTicks date;omega,Nat.add_lt_add_left ?_ 1⟩
  rw [waitTicks,waitTicks,show spent k j (r+1)+1=spent k j r+1+Signal.cost k j by
    unfold spent;rw [Nat.mul_succ];omega]
  exact (Rec.elapsed (fun _ => false) _ _ _ _ _ h.1 h.2.2 h.2.1).1

theorem diagnostic (a p q v : Bool) (k j r : Nat) :
    Rule30.run (Rec.trial (row (input a p q k j)) 1 (-1) v)
      (waitTicks k j r) (site k j r)=(count v k r != 0) := by
  obtain ⟨h,d⟩ := loop a p q v k j r
  have f := (Signal.tap h (d.trans (Signal.expose a k j))).1
  have t := space k j r
  have z := observe (attempt a p q v k j) (room k j r) (spent k j r+1) (port k j r)
    (by omega) t.2.1
  rw [passes_add] at z
  have u := Rec.placed (input a p q k j) 2 1 v (clock k j r) (port k j r)
    (Nat.le_of_lt (ordered k j r).1)
  rw [show clock k j r-1=waitTicks k j r by unfold clock;omega,Rec.edited,run_eq _ 1] at u
  exact u.symm.trans (z.trans f)

theorem signal (a p q : Bool) (k j r : Nat) :
    Rule30.run (row (input a p q k j)) (clock k j r) (site k j r)=(count (p && q) k r != 0) := by
  obtain ⟨h,d⟩ := ordinary_return a p q k j r
  have f := (Signal.tap h (d.trans (Signal.expose a k j))).1
  have t := space k j r
  have e : 1≤spent k j r := by unfold spent Zero.cost Zero.baseline Turn.back;omega
  have z := observe (input a p q k j) (room k j r) (spent k j r-1+1) (port k j r)
    (by omega) t.2.1
  have g : date (room k j r) (spent k j r-1+1)=clock k j r := by
    have := Nat.lt_two_pow_self (n:=room k j r)
    unfold clock waitTicks date;omega
  rw [passes_add,g] at z
  simpa only [site,atTime,Cascade.frame,Int.zero_add] using z.trans f

theorem nand (a p q : Bool) (k j : Nat) (hk : 0<k) :
    Rule30.run (row (input a p q k j)) (clock k j 0) (site k j 0)=(!(p && q)) := by
  rw [signal,count]
  cases p && q
  · exact bne_iff_ne.mpr (Nat.ne_of_gt hk)
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.AndGate
