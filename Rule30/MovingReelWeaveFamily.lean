import Rule30.MovingReelWeavePulse

/-!
Uniform period and size bounds. With a fixed input length all
physical patches share both endpoints. A discrepancy can occur in
any round, with no sender change at earlier successful renewals.
-/
namespace Rule30.MovingReel.Weave
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open Rotor.Front.Pair.Compass.Queue.Flare (first)
open Cancel.Feedback

def start (n : Nat) : Int := 6-143*(1+32*(457+143*↑n)/143)

theorem exterior (u : Data) (j : Int) :
    (j<start u.length → seed u j=ether j) ∧ (159≤j → seed u j=false) := by
  constructor
  · intro l
    apply Cascade.outside _ _ _ (planned _) _
    rw [Cascade.start,extent]
    unfold start at l
    omega
  exact fun h=>Cascade.blank _ _ _ _ (by unfold head;omega)

theorem width_step (n : Nat) : start (n+1)=start n-4576 := by
  unfold start
  omega

theorem pulseRead {u : Data} (h : equal u=true) (c : Cell) (v : Data) :
    let z := seed (u++c::v)
    let n := u.length
    reads z n c=[false,true,false,true,false,true,
      !(run z (late n) 4),run z (late n) 4,run z (early n) 5] := by
  obtain ⟨_,a⟩ := reached h (c::v)
  dsimp only
  rw [a.bits,a.firstBit,a.secondBit]
  simp

theorem delay (n : Nat) :
    let u := List.replicate n (true,true)
    first (seed (u++[(false,true)])) (477+143*n) ∧
      ¬detector.eventually (seed (u++[(false,false)])) := by
  have e : equal (List.replicate n (true,true))=true := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ];exact ih
  have f := (hit (c:=(false,true)) e (by decide) []).1
  rw [List.length_replicate] at f
  refine ⟨f,quiet ?_⟩
  simp [equal]

end Rule30.MovingReel.Weave
