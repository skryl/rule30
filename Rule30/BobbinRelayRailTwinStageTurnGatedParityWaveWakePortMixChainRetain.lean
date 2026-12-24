import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainChoice

/-!
The reset uses both unmodified operand samples. It does not replace them with desired output values.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o d : Int} {s m : Nat} {f : Plan} {r : Bool}

/-- Fixing the first two pairs to the given values is equivalent to
retaining r at D−4 and placing 110 between it and D. -/
theorem retained (a : Delivers x o d s (code r f) (length m)) :
    rail x o s (d-4)=r ∧ rail x o s (d-3)=true ∧
      rail x o s (d-2)=true ∧ rail x o s (d-1)=false := by
  have u : wire x o d s=(true,false) := a 0 (by unfold length;omega)
  have v : wire x o d (s+1)=(!r,false) := a 1 (by unfold length;omega)
  have w : rail x o s (d-2)=true := congrArg Prod.fst u
  have z : rail x o s (d-1)=false := congrArg Prod.snd u
  have b : rail x o (s+1) (d-2)=(!r) := congrArg Prod.fst v
  have c : rail x o (s+1) (d-1)=false := congrArg Prod.snd v
  have h := tick x o s (d-4)
  have k := tick x o s (d-3)
  rw [show d-4+2=d-2 by omega,show d-4+1=d-3 by omega,w,b,Bool.or_true,
    Bool.xor_true] at h
  rw [show d-3+2=d-1 by omega,show d-3+1=d-2 by omega,z,w,c,Bool.true_or,
    Bool.xor_true] at k
  refine ⟨?_,?_,w,z⟩
  · simpa only [Bool.not_not] using congrArg Bool.not h.symm
  simpa only [Bool.not_not,Bool.not_false] using congrArg Bool.not k.symm

/-- The two unknown operands are literal pre-existing cells of the
unmodified orbit. This statement allows arbitrary previous D+2,D+3. -/
def Works (y x : Row) (o d : Int) (s : Nat) (f : Plan) (m : Nat) :=
  rail y o s (d-4)=rail x o s (d-4) ∧
  rail y o s (d-3)=true ∧ rail y o s (d-2)=true ∧ rail y o s (d-1)=false ∧
  (∀(t : Nat) (a : Int),d-2*(↑s-↑t)≤a → rail y o t a=rail x o t a) ∧
  rail y o (s+4) (d+1)=true ∧
  ∀j≤m,block y o d (s+length j)=home
    (result (rail x o s d && !rail x o s (d-4)) f j)

theorem works {y : Row}
    (a : Delivers y o d s (code (rail x o s (d-4)) f) (length m))
    (b : rail x o s (d+1)=true)
    (w : ∀(t : Nat) (a : Int),d-2*(↑s-↑t)≤a → rail y o t a=rail x o t a) :
    Works y x o d s f m := by
  have l : rail y o s (d+1)=true := (w s (d+1) (by omega)).trans b
  have h := retained a
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,w,(startBlock a l).1,?_⟩
  intro j u
  rw [sequence a l j u,w _ _ (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
