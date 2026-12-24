import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteFaceShape

/-!
The four visits vary just the two requested coordinates of the lower register. This comparison imposes no constraint on intervening lanes.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The two selected taps are a,b. Every other lower tap agrees
with the reference word v. -/
def Panel (u v : Tape) (n i j : Nat) (a b : Bool) :=
  u i=a ∧ u j=b ∧ (∀h<n,h≠i → h≠j → u h=v h)

variable {n i j : Nat} {f r : Nat → Nat} {v : Nat → Tape}

theorem view (h : ∀k,Opposite (v (f k)) (v k) n i)
    (u : ∀k,Opposite (v (r k)) (v k) n j)
    (l : i<n) (g : j<n) (e : i≠j) (k : Nat) (z : v k i=false)
    (a b : Bool) :
    Panel (v (slot f r k a b)) (v k) n i j a (b ^^ v k j) := by
  let s := if b then r k else k
  have y : Panel (v s) (v k) n i j false (b ^^ v k j) := by
    unfold s
    cases b with
    | false => exact ⟨z,Bool.false_xor _ |>.symm,fun _ _ _ _ => rfl⟩
    | true =>
      obtain ⟨w,t⟩ := opposite (u k) g
      refine ⟨(t i l e).trans z,?_,fun q p _ x => t q p x⟩
      change v (r k) j=_
      rw [w,Bool.true_xor]
  cases a with
  | false => exact y
  | true =>
    obtain ⟨w,t⟩ := opposite (h s) l
    change Panel (v (f s)) _ _ _ _ _ _
    rw [y.1] at w
    exact ⟨w,(t j g (Ne.symm e)).trans y.2.1,
      fun q p a b => (t q p a).trans (y.2.2 q p a b)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face
