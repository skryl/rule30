import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainProgram

/-!
Left-permutive inverse with a fixed eastern boundary.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Recover a western half-line in one inverse tick. At and east of q
the existing row is fixed. The terminal values up through q are prescribed. -/
def pull (x : Row) (q : Int) (z : Row) : Row :=
  let y : Tape := fun k => z (q-↑k)
  let p := (x (q+1),x q)
  fun i => if q<i then x i else (fromPair y p (q-i).toNat).2

theorem east (x : Row) (q : Int) (z : Row) (i : Int) (a : q≤i) :
    pull x q z i=x i := by
  by_cases v : q<i
  · exact if_pos v
  rw [show i=q by omega]
  simp [pull,fromPair]

theorem values (x : Row) (q : Int) (z : Row) (k : Nat) :
    pull x q z (q-↑k)=(fromPair (fun i => z (q-↑i)) (x (q+1),x q) k).2 := by
  unfold pull
  rw [if_neg (by omega),show (q-(q-↑k)).toNat=k by omega]

theorem pairAt (x : Row) (q : Int) (z : Row) (k : Nat) :
    let w := pull x q z
    (w (q-↑k+1),w (q-↑k))=fromPair (fun i => z (q-↑i)) (x (q+1),x q) k := by
  intro w
  unfold w
  cases k with
  | zero =>
    rw [show q-↑(0:Nat)=q by omega,east _ _ _ _ (by omega),east _ _ _ _ (by omega)]
    rfl
  | succ k =>
    rw [show q-↑(k+1 : Nat)+1=q-↑k by omega,values,values]
    rfl

theorem previous (x : Row) (q : Int) (z : Row) (j : Int) (l : j≤q) :
    Rule30.step (pull x q z) j=z j := by
  let k := (q-j).toNat
  rw [show j=q-↑k by unfold k;omega,Rule30.step,localRule,
    show q-↑k-1=q-↑(k+1 : Nat) by omega,values,fromPair,←pairAt]
  simp only [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
