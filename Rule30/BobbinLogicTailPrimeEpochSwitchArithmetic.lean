import Rule30.BobbinLogicTailPrimeEpochSwitchOperand

/-!
An arbitrary finite operand, an independent positive natural and one
recurrent arithmetic instruction table. Both logical and raw lower
digits can select hold versus arithmetic change. The table is fixed
by the reference orbit and the chosen width. In particular its net
gain over a complete pass cannot depend on the high input.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Split
open Arithmetic (Agree)
open Transit

def Selector (g f : Signals) (m : Nat) :=
  ∀a b,a<b → b<m → ∃aux l r z,∀u v,∃x<2^m,
    Agree m (g x) (Lag.branch aux a b u v) ∧
    (instruction f m x).changes=(z ^^ ((u ^^ l) && (v ^^ r)))

/-- Width and rank may grow arbitrarily. At each fixed choice there
    is one code and one schedule for all operand pairs. -/
theorem arithmetic :
    ∃d R g,Tower (input false empty) d R ∧ Connected (input false empty) R g ∧
      ∀i m,
        let s := input false empty
        let f := physical s R i (g i)
        Independent s d R i (g i) m ∧ Selector logical f m ∧ Selector f f m := by
  obtain ⟨d,e⟩ := blank false
  obtain ⟨R,h⟩ := tower (installed false empty) e
  obtain ⟨g,c⟩ := h.connected e
  refine ⟨d,R,g,h,c,fun i m => ?_⟩
  have p := physical_digits h i (g i)
  exact ⟨machine h e (c i).1 m,fun _ _ lt hi => control_at logical_digits p lt hi,
    fun _ _ lt hi => raw_control p lt hi⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Split
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
