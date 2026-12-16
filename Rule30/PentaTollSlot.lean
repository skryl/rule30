import Rule30.PentaTollFlight

/-! The user circuit has 10,205 ordinary ticks and moves 4,707
sites west. The remaining adapters and flight bring all five
states back to exactly the original sites. -/
namespace Rule30.Penta.Toll
open Rule30.HiddenTile.Holly.Home (period)
open Rule30.Two.Feedback.Five (Held State packet)
open Routing.Op (Pins LeftEq)
set_option Elab.async false

structure Slot where
  load : Row → Row
  guard : ∀{x y : Row} {k : Nat}, Pins x k y → Pins (load x) (14912+k) (load y)

/-- Allow a partial transition relation. The Splice circuit
has three legal data states, while Five has all five. -/
def Carries (q : Slot) (a b : State) :=
  ∀{x y : Row},Held x (q.load y) a → Held (drift x 10205 (-4707)) y b

def circuit (q : Slot) (y : Row) := q.load (gate (flight y))

variable {x y : Row} {q : Slot} {a b : State} {n k : Nat}

theorem Carries.launch (g : Carries q a b) (h : Held x (circuit q y) a) :
    Boarding (drift x 10270 (-4740)) y b := by
  have u := egress (y:=flight y) (g h)
  rw [more] at u
  exact u

theorem Carries.round (g : Carries q a b) (h : Held x (circuit q y) a) :
    Held (run x period) y b := by
  have u := (g.launch h).returned
  rw [more,show (-4740:Int)+4740=0 by decide,origin] at u
  exact u

theorem same (q : Slot) (g : Pins x n y) :
    Pins (circuit q x) (69537+n) (circuit q y) := by
  have z : Pins (flight x) (54527+n) (flight y) := by
    intro j l u
    exact launchSame u (fun i a b => g i (by omega) b)
  rw [show 69537+n=14912+(98+(54527+n)) by omega]
  exact q.guard (gatePins z)

abbrev Program := Nat → Slot
def build (p : Program) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => circuit (p n) (build p (n+1) k)

def supply (p : Program) (n : Nat) : Row := fun j =>
  if j<0 then build p n ((-j).toNat/69537+1) j else false

def row (p : Program) (a : State) : Row := fun j =>
  if j<0 then supply p 0 j else if j<8 then (packet a).testBit j.toNat else false

def Ready (x : Row) (p : Program) (n : Nat) (a : State) := Held x (supply p n) a
def Runs (p : Program) (n : Nat) (s : Nat → State) :=
  ∀k,Carries (p (n+k)) (s k) (s (k+1))

theorem stable (p : Program) (n u v k : Nat) (a : k≤u) (b : k≤v) :
    Pins (build p n u) (69537*k) (build p n v) := by
  induction k generalizing n u v with
  | zero => intro i g h;simp at g;omega
  | succ k ih =>
    cases u with
    | zero => omega
    | succ u =>
      cases v with
      | zero => omega
      | succ v =>
        rw [build,build,show 69537*(k+1)=69537+69537*k by omega]
        exact same (p n) (ih (n+1) u v (by omega) (by omega))

theorem pins (p : Program) (n k : Nat) :
    Pins (supply p n) (69537*k) (build p n k) := by
  intro j l u
  rw [supply,if_pos u]
  exact stable p n ((-j).toNat/69537+1) k (min ((-j).toNat/69537+1) k) (Nat.min_le_left _ _)
    (Nat.min_le_right _ _) j (by omega) u

theorem installed (p : Program) (n : Nat) :
    LeftEq (supply p n) (circuit (p n) (supply p (n+1))) := by
  intro j u
  let k := (-j).toNat/69537
  rw [supply,if_pos u,build]
  exact (same (p n) (pins p (n+1) k) j (by unfold k;omega) u).symm

theorem seed (p : Program) (a : State) : Ready (row p a) p 0 a := by
  constructor
  · intro j u;rw [row,if_pos u]
  intro j l
  simp only [row,Int.zero_add,if_neg (by omega : ¬(j:Int)<0),if_pos (by omega : (j:Int)<8),
    Int.toNat_ofNat]

end Rule30.Penta.Toll
