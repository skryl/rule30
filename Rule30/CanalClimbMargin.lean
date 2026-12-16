import Rule30.CanalClimbHorizon
import Rule30.WatchHeadCanalWitness

/-! For the particular 93-bit header there is a much smaller margin.
The final twelve bits do not occur anywhere earlier in the prefix. -/
namespace Rule30.CanalClimb
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

namespace Margin

/-- Count back from the last cell in the header. -/
def digit (i : Nat) : Bool :=
  if i < 93 then (stage 0).word.testBit (92-i) else ground 0 ((i-93)%533)

theorem read {b : Int} {x : Row} (h : (stage 0).At x b) (i : Nat) :
    x (b+93-↑i) = digit i := by
  unfold digit
  split
  · rename_i s
    rw [show b+93-↑i=b+1+↑(92-i:Nat) by omega]
    exact (h.2 (92-i) (by change 92-i<93; omega)).symm
  · rename_i s
    rw [show b+93-↑i=b-↑(i-93:Nat) by omega,h.1,period]
    rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4000 in
private theorem checked : ∀ k : Fin 625, ¬∀ i : Fin 12,
    digit i.val = digit (i.val+(k.val+1)) := by
  decide +kernel

theorem distinct (p : Nat) (hp : 0<p) :
    ∃ i : Nat, i<12 ∧ digit i ≠ digit (i+p) := by
  apply Classical.byContradiction
  intro h0
  have g : ∀ i : Fin 12, digit i.val=digit (i.val+p) := by
    intro i
    exact Classical.byContradiction fun ne => h0 ⟨i.val,i.isLt,ne⟩
  by_cases h : p<93
  · apply checked ⟨p-1,by omega⟩
    simpa only [show p-1+1=p by omega] using g
  let k := (p-93)%533
  apply checked ⟨92+k,by unfold k;omega⟩
  intro i
  change digit i.val = digit (i.val+(92+k+1))
  rw [g i,digit,digit,if_neg (by omega),if_neg (by omega),
      show (i.val+p-93)%533=(i.val+(92+k+1)-93)%533 by unfold k;omega]

/-- Eleven matching bits are possible, so twelve is minimal for
this single-row suffix comparison. -/
theorem eleven : ∀ i : Fin 11, digit i.val = digit (i.val+286) := by
  decide +kernel

end Margin

theorem Installed.price {x : Row} {d r : Int} {n p : Nat}
    (a : Installed x d n) (e : East x r p) :
    d+107*↑n+83 ≤ r+↑p := by
  obtain ⟨i,h,ne⟩ := Margin.distinct p e.1
  by_cases h0 : d+107*↑n+83 ≤ r+↑p
  · exact h0
  let j := d+123*↑n+93-↑(i+p:Nat)
  have q := (e.later (16*n)).2 j (by unfold j;omega)
  rw [show j+↑p=d+123*↑n+93-↑i by unfold j;omega,Margin.read a] at q
  exact False.elim (ne (q.trans (Margin.read a (i+p))))

end Rule30.CanalClimb
