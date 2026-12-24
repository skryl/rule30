import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandRetain

/-! A finite controller gives an infinite row of instructions.
The current western cell only depends on strictly earlier cells of
the following phase. This defines a simultaneous fixed point. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Loop
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Control (n : Nat) where
  op : Fin n → Op
  next : Fin n → Fin n

variable {n : Nat} (a : Control n)

def header (q : Fin n) := patch (a.op q) (a.op (a.next q)).m.castSucc

def approx : Nat → Fin n → Nat → Bool
  | 0, _ => fun _ => false
  | t+1, q => pull (header a q) (approx t (a.next q))

theorem trailEq {p r : Nat → Bool} (w k : Nat)
    (g : ∀i,i<k+8 → p i=r i) : trail w p k=trail w r k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [trail,trail,g _ (by omega),ih (fun i h => g i (by omega))]

theorem localPull {p r : Nat → Bool} (w j : Nat)
    (g : ∀i,i<j → p i=r i) : pull w p j=pull w r j := by
  unfold pull
  split
  · rfl
  rw [trailEq (r:=r) _ _ (fun i h => g i (by omega))]

theorem stable (j t v : Nat) (q : Fin n) (u : j<t) (z : j<v) :
    approx a t q j=approx a v q j := by
  induction j using Nat.strongRecOn generalizing t v q with
  | ind j ih =>
    cases t with
    | zero => omega
    | succ t =>
      cases v with
      | zero => omega
      | succ v =>
        rw [approx,approx]
        exact localPull _ _ (fun i l => ih i l t v _ (by omega) (by omega))

def tape (q : Fin n) (j : Nat) := approx a (j+1) q j

theorem equation (q : Fin n) : tape a q=pull (header a q) (tape a (a.next q)) := by
  funext j
  change approx a (j+1) q j=_
  rw [approx]
  exact localPull _ _ (fun i l => stable a i j (i+1) _ l (by omega))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Loop
