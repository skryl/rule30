import Rule30.BobbinLogicDepthCarryPins

/-! Every chosen operation, including both ticks of every repetition, occurs again with the same operands and polarities on an infinite sequence of visits. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

variable {a b : Bool} {p d k : Nat} {w : Row}

/-- The marker plus four data bits complete a full return in at most
32 epochs. An arbitrary continuation farther west is allowed. -/
theorem restored (r : Record (program a b) p d) (h : Admits a b d w) :
    Fix w (p*32) (atDepth (d+4)-1) := by
  have g : Fix w p (atDepth d) := by
    intro i l
    exact (carried h p _ (by omega)).trans ((r.still i l).trans (h i (by omega)).symm)
  have v := twice (twice (twice (twice (twice g))))
  simp only [←Nat.mul_two,Nat.mul_assoc] at v
  rw [show atDepth (d+4)-1=atDepth d-1-1-1-1-1 by unfold atDepth;omega]
  exact v

def same (x y : Row) (d : Nat) :=
  ∀t m : Nat,m≤d+4 → cell x t m=cell y t m

theorem replay (r : Record (program a b) p d) (h : Admits a b d w) (n j : Nat) :
    same (epoch w p (2*(n+16*j)+1)) (epoch w p (2*n+1)) d := by
  have m := scale (restored r h) j
  have g : Match (epoch w p (2*(n+16*j)+1)) (epoch w p (2*n+1)) (atDepth (d+4)-1) := by
    rw [epoch,epoch,show 2*(n+16*j)+1=32*j+(2*n+1) by omega,Nat.mul_add,←Nat.mul_assoc,
      ←Bridge.add]
    exact carried m _
  intro t i l
  exact carried g t _ (by unfold atDepth;omega)

theorem again {x y : Row} {t : Nat} {u f v z : Bool}
    (e : same x y d) (g : Has y t d u f v z) : Has x t d u f v z :=
  ⟨(e _ _ (by omega)).trans g.enable,(e _ _ (by omega)).trans g.drive,
    (e _ _ (by omega)).trans g.compare,(e _ _ (by omega)).trans g.old⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
