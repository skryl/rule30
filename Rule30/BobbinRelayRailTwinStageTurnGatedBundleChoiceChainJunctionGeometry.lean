import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJunctionBranch

/-!
Two constant-stride paths with exactly one meeting. No moving pilot
is needed at the payment region or at a second return position.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Junction
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded channels weight payment)
open Flow.Paths (Point tap localStep)

open Tag.Return.Needle (stamp)
variable {G d A a k t m V : Nat} {b : Bool}

def span (d : Nat) := 2*d-1
def speed (G d a : Nat) := scale G*span d-a
def lead (G d A a V m : Nat) :=
  Flow.Paths.join (beat G d V) (beat G ((span d+1)*m) ((A+speed G d a)*m))
def chase (G d A a V k t : Nat) :=
  Flow.Paths.join (Flow.Paths.join (mark G A k) (beat G d V))
    (beat G (span d*t) (speed G d a*t))

theorem nonparallel (g : 2≤G) (p : 0<d) (v : a≤G) (b : Bool) :
    rate G d b*span d≠speed G d a := by
  have m : 0<span d := by rw [span];omega
  cases b with
  | false =>
    have e := Nat.mul_lt_mul_of_pos_right (show scale G<pace G d by rw [pace];omega) m
    change pace G d*span d≠scale G*span d-a
    omega
  | true =>
    have e := Nat.mul_lt_mul_of_pos_right
      (show Dispatch.charge G+a<scale G by rw [Dispatch.charge,scale];omega) m
    have f := Nat.le_mul_of_pos_right a m
    rw [Nat.add_mul] at e
    change Dispatch.charge G*span d≠scale G*span d-a
    omega

theorem linear {U P W : Nat} (s : U*P≠W) :
    (k+P*t=(P+1)*m ∧ U*k+W*t=(U+W)*m) ↔ k=m ∧ k=t := by
  rw [Nat.succ_mul,Nat.add_mul]
  constructor
  · rintro ⟨e,f⟩
    have z := congrArg (U*·) e
    dsimp only at z
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc] at z
    have a : U*P*t+W*m=U*P*m+W*t := by omega
    rcases Nat.lt_trichotomy t m with v|v|v
    · obtain ⟨y,h⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt v)
      have q := a
      rw [h,Nat.mul_add W,Nat.mul_add (U*P)] at q
      exact False.elim (s (Nat.eq_of_mul_eq_mul_right (show 0<y by omega) (by omega)))
    · subst t;omega
    obtain ⟨y,h⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt v)
    rw [h,Nat.mul_add W,Nat.mul_add (U*P)] at a
    exact False.elim (s (Nat.eq_of_mul_eq_mul_right (show 0<y by omega) (by omega)))
  rintro ⟨rfl,rfl⟩
  omega

theorem meeting (g : 2≤G) (p : 0<d) (v : a≤G) :
    chase G d (rate G d b) a V k t=lead G d (rate G d b) a V m ↔ k=m ∧ k=t := by
  rw [lead,chase,mark,Balanced.sum,Balanced.sum,Balanced.sum,Balanced.same (by omega)]
  rw [←linear (nonparallel g p v b)]
  constructor <;> rintro ⟨x,y⟩ <;> omega

end Junction

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
