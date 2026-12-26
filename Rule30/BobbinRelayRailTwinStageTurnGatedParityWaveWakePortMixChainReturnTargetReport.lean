import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetCounter

/-!
Every requested target is present before its write. Only the last target enters the counter interval.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Each target is separately supplied. The last interval counts
    through the tick immediately following the final input pair. -/
def Output (x : Row) (o d : Int) (s p k n : Nat) (w : Nat → Bool) (b : Bool) :=
  let t := s+length (last p k)
  (∀i≤k,Fired x o d (s+length (atSlot p (i+1))) b (w i)) ∧
    (∀j≤12*n+1,value x o d (t+j)=(number b (w k)+j)%4) ∧
    Fired x o d (t+12*n) b (w k)

variable {x : Row} {o d : Int} {s m p k n : Nat}
  {f : Plan} {w : Nat → Bool} {r b : Bool}

theorem complete (h : Delivers x o d s (code r (script f w m p k)) (length (finish p k n)))
    (e : m≤p) (q : ∀i≤finish p k n,block x o d (s+length i)=home
      (result b (script f w m p k) i)) :
    (∀i≤m,block x o d (s+length i)=home (result b f i)) ∧
    Output x o d s p k n w (result b f m) ∧
    result b (script f w m p k) (finish p k n)=result b f m := by
  have l : p≤finish p k n := by unfold finish last atSlot;omega
  have a := q p l
  rw [carryIn _ _ _ _ _ _ _ (Nat.le_refl _),show min p m=m by omega] at a
  have c := countdown h a
  have t := c (12*n) (Nat.le_refl _)
  rw [show 12*n=4*(3*n) by omega,full,show 4*(3*n)=12*n by omega] at t
  refine ⟨?_,⟨fun i v => fire (sequence h a i v),tally c,fire t⟩,?_⟩
  · intro i v
    rw [q i (by omega),carryIn _ _ _ _ _ _ _ (by omega),show min i m=i by omega]
  have y := q _ (Nat.le_refl _)
  rw [show s+length (finish p k n)=s+length (last p k)+12*n by unfold finish length;omega] at y
  exact congrArg Block.y (y.symm.trans (congrArg Rack.face t))

theorem unpad (f : Plan) (m : Nat) (r : Bool) {i : Nat} (l : i<length m) :
    code r (pad f m) i=code r f i := by
  by_cases u : i<5
  · rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with a|a|a|a|a <;> rw [a] <;> rfl
  obtain ⟨j,g⟩ := Nat.exists_eq_add_of_le (show 5≤i by omega)
  rw [show i=j+5 by omega,code,code,pad,if_pos (by unfold length at l;omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
