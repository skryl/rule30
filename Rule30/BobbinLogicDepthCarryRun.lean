import Rule30.BobbinLogicDepthCarryReturn
import Rule30.BobbinLogicDepthCarryWheel

/-! Every sufficiently deep generated marker gives an arbitrarily long series of repeated controlled writes, using the returned answer. The initial controller does not depend on the depth. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

variable {a b : Bool} {p d k : Nat} {z : Row}

theorem room (r : Record (program a b) p d) (h : Admits a b d z)
    (n : Nat) (l : 4*k+1<d) (i : Nat) (g : i<2*k) :
    Blank (epoch z p (2*n+1)) (turn a b p d+i) d := by
  rcases soon a b p d with e|e
  · rw [e]
    exact quiet r h n _ (by omega)
  rw [e,Nat.add_assoc]
  exact quiet r h n _ (by omega)

def Run (a b : Bool) (p d k : Nat) (x : Row) :=
  let t := turn a b p d
  let u := recordBit x d
  let w := firstAnswer x d
  Range.Pulse x d ∧ w=(targetBit x d ^^ u) ∧
    Chain x t d k (u ^^ mask a b p d t) (w ^^ polarity a b p d)
      (cell x t (d+3)) (cell x t (d+4))

theorem execute (r : Record (program a b) p d) (h : Admits a b d z)
    (n : Nat) (l : 4*k+1<d) :
    Run a b p d k (epoch z p (2*n+1)) := by
  obtain ⟨f,g⟩ := returns r h n
  exact ⟨Range.pulse r h n,write r h n,
    repeated k (room r h n l) ⟨f,g,rfl,rfl⟩⟩

theorem original (a b : Bool) (limit k : Nat) :
    let z := program a b
    ∃p d : Nat,limit<d ∧ 4*k+1<d ∧ d≤2*p ∧ Record z p d ∧
      ∀n,Run a b p d k (epoch z p (2*n+1)) := by
  obtain ⟨d,l,u,r⟩ := existsRecord a b (limit+4*k+1)
  exact ⟨_,d,by omega,by omega,u,r,fun n => execute r (fun _ _ => rfl) n (by omega)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
