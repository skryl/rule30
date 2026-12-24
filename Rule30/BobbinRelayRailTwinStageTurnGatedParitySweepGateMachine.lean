import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepGateAction

/-!
Conditional access to arbitrary finite programs. Literal operands and triggered physical outputs on a hit, full independence of those fields on a miss.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- One fixed-width physical receiver for every input pair and guard bit.
Choose either complete menu before adding the counts. The same local
reader detects the arithmetic report and the ray for the subsequent
writes, independent of every choice of menu. -/
theorem machine {n i j : Nat} (f : i<2^n) (g : j<2^n) (h : Rear.cost j≤i)
    (k : Nat) (c : Bool) :
    let p := j != 0
    let t := endAt (charge n k i j)
    let y := reference n k i j c
    ∃q,(q=mark n k ↔ i-Rear.cost j=0) ∧
      (i-Rear.cost j≠0 → q+10*k<mark n k) ∧
      ∀m : Menu,
        let x := row n k i j c (words m)
        Selected x t q p c ∧
        (i-Rear.cost j=0 → ∀s<k,Carries x t q p s (m p s)) ∧
        (i-Rear.cost j≠0 → ∀s<k,Same x y t q p s) := by
  obtain ⟨q,a,b,z,w,l⟩ := within f g h k c
  refine ⟨q,z,w,?_⟩
  intro m
  refine ⟨selected f g c _ a b l,?_,?_⟩
  · intro e s u
    rw [z.mpr e]
    apply fires
    intro v d
    exact (supply f g h e c (words m) u d).trans (recover _ _ _ _ d)
  exact fun e _ u => noChange (linked f g k c (words m)) (w e) u

theorem backgrounds (n k i j : Nat) (c : Bool) (x : Tape) :
    (∀z : Int,↑(depth (size n k) (2*i) j+407 : Nat)<z → row n k i j c x z=false) ∧
    ∀q≥max (mark n k+1+10*k) 216,row n k i j c x (-908-↑q)=stripe false q := by
  refine ⟨?_,?_⟩
  · intro z l
    unfold row fit Double.config RingScan.row
    exact if_pos (by omega)
  intro q l
  rw [row,left,Gate.outside _ _ _ _ (by omega),farPlate q (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
