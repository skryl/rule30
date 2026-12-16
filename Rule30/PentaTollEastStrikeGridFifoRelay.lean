import Rule30.PentaTollEastStrikeGridFifoRelayPath

/-! Recurrent read, modify and write. The stored bit selects an
early or a late live input. The two bits determine a new stored
bit or a stop, which is absorbing. Each command takes three slots. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Relay
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
open Block (Bit packet)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 650

abbrev Program := Nat → Rule
inductive Instruction where
  | arm
  | collect
  | gate (f : Rule)

def stage : Instruction → Row → Row
  | .arm => Dual.early
  | .collect => Dual.late
  | .gate f => reduce f

theorem stagePins (c : Instruction) {x y : Row} {n : Nat} (h : Pins x n y) :
    Pins (stage c x) (524288+n) (stage c y) := by
  cases c with
  | arm => exact Dual.earlyPins h
  | collect => exact Dual.latePins h
  | gate f => exact reducePins f h

def controller : Controller Instruction := ⟨stage,fun c {_ _ _} h => stagePins c h⟩
def plan (p : Program) (k : Nat) : Instruction :=
  if k%3=0 then .arm else if k%3=1 then .collect else .gate (p (k/3))
def supply (p : Program) := controller.supply (plan p)
def install (p : Program) (n r : Nat) (b : Bit) :=
  controller.install (plan p) (3*n) (3*r) (packet none b)
def low (x : Row) (j : Nat) := pickup x (3*j)
def high (x : Row) (j : Nat) := pickup x (3*j+1)
def stored (p : Program) (b : Bit) (x : Row) : Nat → Bit
  | 0 => b
  | j+1 => apply (p j) (stored p b x j) (low x j) (high x j)
def state (p : Program) (b : Bit) (x : Row) (k : Nat) :=
  let j := k/3
  let q := stored p b x j
  if k%3=0 then packet none q else if k%3=1 then Dual.buffer q (low x j)
  else packet q (Dual.second q (low x j) (high x j))
def event (p : Program) (b : Bit) (x : Row) (k : Nat) := (stored p b x (k/3)).isNone

variable {x y : Row} {p : Program} {n r k j : Nat} {b : Bit}

theorem repeats (h : Controller.Repeats p n r) : Controller.Repeats (plan p) (3*n) (3*r) := by
  refine ⟨by have := h.1;omega,?_⟩
  intro i l
  rw [plan,plan,show (i+3*r)%3=i%3 by omega,show (i+3*r)/3=i/3+r by omega,h.2 _ (by omega)]

theorem update (a : Bool) (e : stored p b x j=some a) :
    stored p b x (j+1)=p j a (pickup x (3*j+a.toNat)) := by
  rw [stored,e,apply]
  cases a <;> simp [low,high]

theorem persists (h : stored p b x j=none) (d : Nat) : stored p b x (j+d)=none := by
  induction d with
  | zero => exact h
  | succ d ih => rw [←Nat.add_assoc,stored,ih];rfl

theorem recurring (p : Program) (b : Bit) (k : Nat)
    (h : Held (run x (524288*k)) (stage (plan p k) y) (state p b x k)) :
    Write.Round (run x (524288*k)) y (state p b x (k+1)) (event p b x k) := by
  rw [plan,state] at h
  rw [state,event]
  by_cases d : k%3=0
  · rw [if_pos d,stage,if_pos d] at h
    rw [if_neg (by omega),if_pos (by omega),show (k+1)/3=k/3 by omega,
      low,pickup,show 3*(k/3)=k by omega,run_add]
    exact Dual.arm _ h
  rw [if_neg d,if_neg d] at h
  by_cases a : k%3=1
  · rw [if_pos a,stage,if_pos a] at h
    rw [if_neg (by omega),if_neg (by omega),show (k+1)/3=k/3 by omega,
      high,pickup,show 3*(k/3)+1=k by omega,run_add]
    exact Dual.collect _ _ h
  rw [if_neg a,stage,if_neg a] at h
  rw [if_pos (by omega),show (k+1)/3=k/3+1 by omega,stored]
  exact Relay.cycle _ _ _ _ h

theorem each (h : Held (run x (524288*k)) (supply p k) (state p b x k)) :
    Write.Round (run x (524288*k)) (supply p (k+1))
      (state p b x (k+1)) (event p b x k) :=
  recurring p b k ⟨h.base.trans (controller.assembled (plan p) k),h.data⟩

theorem runs (h : Held x (supply p 0) (packet none b)) (k : Nat) :
    Held (run x (524288*k)) (supply p k) (state p b x k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have a := (each ih).next
    rw [Nat.mul_succ,run_add]
    exact a

theorem built (h : Controller.Repeats p n r) (b : Bit) (u : List Bool) :
    (install p n r b).row u=controller.row (plan p) (packet none b) u :=
  controller.built (repeats h)
    (fun k => (runs (p:=p) (b:=b) (controller.seed (plan p) (packet none b) []) k).base) u

theorem seed (h : Controller.Repeats p n r) (b : Bit) (u : List Bool) :
    Held ((install p n r b).row u) (supply p 0) (packet none b) := by
  rw [built h]
  exact controller.seed _ _ _

theorem east (h : Controller.Repeats p n r) (b : Bit) (u : List Bool) (j : Int) (l : 8≤j) :
    (install p n r b).row u j=u[(j-8).toNat]?.getD false := by
  rw [built h,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem pin (h : Controller.Repeats p n r) (b : Bit) (u : List Bool) (k : Nat) :
    let x := (install p n r b).row u
    run x (524288*k+69556) (-8)=event p b x k := by
  dsimp only
  rw [run_add,(each (runs (seed h b u) k)).contact]

theorem vacant (p : Program) (b : Bit) (x : Row) (k : Nat) :
    event p b x k=true ↔ stored p b x (k/3)=none := by
  rw [event]
  cases stored p b x (k/3) <;> simp

theorem pulse (h : Controller.Repeats p n r) (b : Bit) (u : List Bool) (t : Nat) :
    let x := (install p n r b).row u
    Sparse.probe x t ↔ ∃k,t=524288*k+70515 ∧ stored p b x (k/3)=none := by
  dsimp only
  let x := (install p n r b).row u
  have a : Window.Tracks x (event p b x) := by
    intro k
    rw [run_add]
    exact (each (runs (seed h b u) k)).window
  have z : Sparse.Tracks x (event p b x) := by
    intro k
    rw [run_add]
    exact (each (runs (seed h b u) k)).sparse
  rw [Sparse.equivalent z a,Window.equivalent a,Window.allTicks a]
  simp only [vacant,x]

theorem exactTimes (h : Controller.Repeats p n r) (b : Bit) (u : List Bool) (t : Nat) :
    let x := (install p n r b).row u
    Plate.alarm.fires (run x t) ↔ ∃k,t=524288*k+69537 ∧ stored p b x (k/3)=none := by
  refine Plate.exactTimes (pulse h b u) ?_ t
  intro k e
  have a := each (runs (seed h b u) k)
  have z := (vacant _ _ _ _).mpr e
  rw [run_add,run_add]
  exact ⟨a.ready z,a.contact.trans z⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Relay
