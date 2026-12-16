import Rule30.CanalClimbCut

/-! Six fresh links with only ten writable sites and a period-286
eastern exterior. This attains the universal bound on patch plus
period. The exterior may change when choosing another duration. -/
namespace Rule30.CanalClimb
open Packet Plan.Packed

def edgeWord : Nat :=
  0x14a082a22696e8a80269de6d4748bf09d0336b27f3becdb84bb2c1f09a96d988bc335fec

def trial : Row := fun i => edgeWord.testBit ((i-22)%286).toNat

theorem trialEast (r : Int) : East trial r 286 := by
  refine ⟨by decide,fun i _ => ?_⟩
  rw [trial,trial,show (i+↑(286:Nat)-22)%286=(i-22)%286 by omega]

private def cone : Nat := edgeWord >>> 275 ||| edgeWord <<< 11 ||| edgeWord <<< 297

set_option maxHeartbeats 6000000 in
private theorem packed : Has trial 11 361 cone := by
  have h : ∀ i : Fin 361, cone.testBit i.val=trial (11+↑i.val) := by decide +kernel
  exact fun i l => h ⟨i,l⟩

set_option maxHeartbeats 6000000 in
theorem trialMatch : Matches trial 0 11 2 := by
  have h : ∀ i : Fin 297, (evolve cone 32).testBit (296-i.val) =
      Margin.digit i.val := by decide +kernel
  intro i g
  have a := packed.after (m:=297) 32 (by decide) (296-i) (by omega)
  rw [show (11:Int)+↑(32:Nat)+↑(296-i:Nat)=0+123*↑(2:Nat)+93-↑i by omega] at a
  exact a.symm.trans (h ⟨i,by omega⟩)

theorem tight : ∃ x : Row, Installed x 0 2 ∧ East x 11 286 ∧
    ∀ (y : Row) (r : Int) (p : Nat), Installed y 0 2 → East y r p → 11+286 ≤ r+↑p := by
  obtain ⟨x,_,s,a⟩ := trialMatch.possible
  refine ⟨x,a,⟨by decide,?_⟩,?_⟩
  · intro i v
    rw [s i v,s _ (by omega)]
    exact (trialEast 11).2 i v
  intro y r p b e
  have := b.price e
  omega

end Rule30.CanalClimb
