import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepGatePin

/-!
A prepared payload can never alter any lower ray, including the width mark.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Through (x y : Row) (F : Nat) :=
  ∀t z,site t F≤z → Rule30.run x t z=Rule30.run y t z

variable {x y : Row} {N i j F : Nat}

theorem through (h : ∀z,site 0 F≤z → x z=y z) :
    Through x y F := by
  intro t z l
  induction t generalizing z with
  | zero => exact h z l
  | succ t ih =>
    unfold site at *
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,
        ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem Through.ray (h : Through x y F) (t q : Nat) (l : q≤F) :
    layer x t q=layer y t q :=
  h _ _ (by unfold site;omega)

theorem left (N i j : Nat) (c : Bool) (x : Tape) (q : Nat) :
    fit N i j c x (-908-↑q)=x q := by
  have e := congrFun (layerEq (Rec.concat (tape N i j c) (depth N i j+1315) x)
    (depth N i j) 0) q
  rw [steps,Rec.tail] at e
  exact e

theorem right (N i j : Nat) (c : Bool) (x : Tape) (z : Int) (l : -908<z) :
    fit N i j c x z=initial N i j c z := by
  unfold fit initial Double.config RingScan.row
  split
  · rfl
  exact if_pos (by omega)

theorem coherent (u : i≤N) (v : j≤N) (c : Bool) (p : Tape)
    (s : ∀q≤F,p q=invert plate F q) :
    Through (fit N i j c p) (change (initial N i j c) F) F := by
  apply through
  intro z k
  by_cases l : -908<z
  · rw [right _ _ _ _ _ _ l,change,if_neg (by omega)]
  let q := (-908-z).toNat
  have d : z= -908-↑q := by unfold q;omega
  rw [d,left,s q (by unfold q;unfold site at k;omega),change,
     (patch u v c).1 q,invert]
  split <;> split <;> first | rfl | omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
