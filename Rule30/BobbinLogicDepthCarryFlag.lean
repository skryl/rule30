import Rule30.BobbinLogicDepthCarryResult

/-! The last two-tick operation can finish on the crossing itself. The decision is constant along the quiet part of the reset. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

def flag (r : Row) (t d : Nat) :=
  gate (cell r t (d+1)) (cell r t (d+2)) (cell r t (d+3))

variable {r : Row} {t d : Nat}

theorem unchanged (h : Blank r t d) :
    flag r (t+1) d=flag r t d := by
  have m : Has r t d (cell r t (d+1)) (cell r t (d+2))
      (cell r t (d+3)) (cell r t (d+4)) := ⟨rfl,rfl,rfl,rfl⟩
  have g := launch h m
  rw [flag,g.enable,g.drive,g.compare,flag]
  exact (show ∀u x y : Bool,gate u (x ^^ u) (y ^^ (x || u))=gate u x y by decide) _ _ _

/-- The last two ticks use only the zero at depth d on the first tick.
Even if the next marker is one step away, the updated Z is available. -/
theorem writesNow (h : cell r t d=false) :
    cell r (t+2) (d+4)=(cell r t (d+4) ^^ flag r t d) := by
  rw [localStep r (t+1) (d+2),localStep r t (d+2),localStep r t (d+1),
    localStep r t d,h,flag]
  exact (show ∀u x y z : Bool,
    ((z ^^ (y || x)) ^^ ((y ^^ (x || u)) || (x ^^ (u || false))))=(z ^^ gate u x y)
    by decide) _ _ _ _

variable {a b : Bool} {p : Nat} {z : Row}

theorem sinceReset (rec : Record (program a b) p d) (g : Admits a b d z)
    (n v : Nat) (l : 2*v ≤ d) :
    flag (epoch z p (2*n+1)) (p+v) d = flag (epoch z p (2*n+1)) p d := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [←Nat.add_assoc,unchanged (quiet rec g n v (by omega)),ih (by omega)]

theorem atArrival (rec : Record (program a b) p d) (g : Admits a b d z)
    (n : Nat) (l : 7≤d) :
    let x := epoch z p (2*n+1)
    let w := p+(lag d-2)
    flag x w d=flag x p d ∧
      flag x w d=flag x (turn a b p d) d ∧
      cell x (p+lag d) (d+4)=(cell x w (d+4) ^^ flag x w d) := by
  have q := quiet rec g n (lag d-2) (by unfold lag;omega)
  have f := sinceReset rec g n (lag d-2) (by unfold lag;omega)
  refine ⟨f,?_,?_⟩
  · rw [f]
    rcases soon a b p d with e|e
    · rw [e]
    rw [e,sinceReset rec g n 1 (by omega)]
  dsimp only
  rw [show p+lag d=p+(lag d-2)+2 by unfold lag;omega]
  exact writesNow q.2.1

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
