import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedLoop

/-!
A whole family of two-counter machines now shares one external contact
protocol. In particular its bounded finite control contains no residue
table. Only the periodic stock carries the actual instructions.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

open Flow.Paths (Point)

variable {m : Nat} {M : Machine} {G i n : Nat} {x : Row} {p : Point}

def scale (d : Nat) := d*(3*d)+3*d+2

theorem coefficient (u : Two.Ray.Table m) (s : Nat) :
    opcode (Two.Residue.compile u) s ≤ 3*(Two.Residue.compile u).d+1 ∧
    (line (Two.Residue.compile u) s).b < 3*(Two.Residue.compile u).d := by
  have t := Nat.mod_lt s (Two.Residue.compile u).pos
  unfold opcode line
  cases e : (Two.Residue.compile u).lookup s with
  | none =>
    change 0≤3*(Two.Residue.compile u).d+1 ∧ s%(Two.Residue.compile u).d<3*(Two.Residue.compile u).d
    omega
  | some z =>
    have l := Two.Residue.shape u ⟨_,t⟩ z e
    have h := l.1
    obtain ⟨v,w,r⟩ := l.2
    have x : v≤18 := by simp at w;omega
    have y := Nat.mul_le_mul_left (m+1) x
    change z.a+1≤3*Two.Residue.radix m+1 ∧ z.b<3*Two.Residue.radix m
    unfold Two.Residue.radix
    omega

theorem spacious (u : Two.Ray.Table m) : Fits (Two.Residue.compile u) (scale (Two.Residue.compile u).d) := by
  intro s _
  have h := coefficient u s
  have y := Nat.mul_le_mul_left (Two.Residue.compile u).d (Nat.succ_le_of_lt h.2)
  rw [Nat.succ_eq_add_one] at y
  rw [payment,scale]
  omega

theorem machine (u : Two.Ray.Table m) (c : Two.Ray.State m)
    (f : Live x (Two.Residue.compile u) (scale (Two.Residue.compile u).d) (Two.Residue.encode c)) :
    detects x (scale (Two.Residue.compile u).d) (Two.Residue.compile u).d ↔ Halts (Two.step u) (Two.stopped u) c :=
  (exact (spacious u) f).trans (Two.Residue.equivalent u c).symm

theorem stateAt (u : Two.Ray.Table m) (c : Two.Ray.State m)
    (f : Live x (Two.Residue.compile u) (scale (Two.Residue.compile u).d) (Two.Residue.encode c))
    (w : AtPort x (scale (Two.Residue.compile u).d) (Two.Residue.compile u).d n p) :
    Live (Flow.Relay.move x p) (Two.Residue.compile u) (scale (Two.Residue.compile u).d)
      (Two.Residue.encode (iterateSource (Two.step u) c n)) := by
  rw [←Two.Residue.trajectory]
  exact (invariant (spacious u) f w).2

theorem cellAt (u : Two.Ray.Table m) (c : Two.Ray.State m)
    (f : Live x (Two.Residue.compile u) (scale (Two.Residue.compile u).d) (Two.Residue.encode c))
    (w : AtPort x (scale (Two.Residue.compile u).d) (Two.Residue.compile u).d n p) :
    alarm (Flow.Relay.move x p) (scale (Two.Residue.compile u).d) ↔
      Two.stopped u (iterateSource (Two.step u) c n) :=
  (stops (spacious u) (stateAt u c f w)).trans (Two.Residue.test u _)

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
