import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateRead

/-!
No count is stored while waiting for the delayed high. Each arm enters a blind periodic train of return pulses.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Mate
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Two.Ray (Table)
open Dwell (Supported)

variable {d j k m : Nat} {x : Row} {M : Machine} {s : Bool}
  {p q : Point} {i : Fin 5}

theorem waitLow (t : tap x (waitAt p d s i m).pos=false) :
    step x d s (waitAt p d s i m)=waitAt p d s i (m+1) := by
  dsimp only [waitAt] at t
  simp only [step,waitAt,sense,t,table,Bool.false_eq_true,ite_false,slide _ Dwell.pin,
    Balanced.associating p (mark _ _ _ _) (again _ _ _),nextMark (present i)]

theorem waitHigh (t : tap x (waitAt p d s i m).pos=true) :
    step x d s (waitAt p d s i m)=sendAt p d s i m 1 := by
  dsimp only [waitAt] at t
  simp only [step,waitAt,sense,t,table,ite_true,sendAt,slide _ Dwell.pin,
    Balanced.associating p (mark _ _ _ _) (exitTo _ _ _),endAt (present i)]

theorem sending (x : Row) (d : Nat) (s : Bool) (p : Point) (i : Fin 5) (m k : Nat) :
    step x d s (sendAt p d s i m k)=sendAt p d s i m (k+1) := by
  simp only [step,sendAt,sense,table,slide _ Dwell.pin,
    Balanced.associating p (pulse _ _ _ _ _) (retreat _ _ _),nextPulse (present i)]

theorem rows (f : Port x M j) (g : Supported M) (l : ¬M.done j) (e : value i=Dwell.key M j)
    (s : Bool) (q : Point) (a : k+1≤Dwell.delay M j) :
    signal x M.d s q ↔ Emit x M.d s (waitAt (hit M.d s j) M.d s i (k+1)) q := by
  induction k with
  | zero => exact waiting f l e s q
  | succ k ih =>
    have y := Dwell.waitBounds g l
    have w := delayBit (m:=k+1) f s l (present i) (by omega) (by omega)
    have t : tap x (waitAt (hit M.d s j) M.d s i (k+1)).pos=false := by
      rw [Bool.eq_false_iff]
      intro v;have := (w.mp v).1;omega
    rw [ih (by omega),←waitLow t,waitAt,quiet (by intro i y;cases y)]

theorem replies (f : Port x M j) (g : Supported M) (l : ¬M.done j) (e : value i=Dwell.key M j)
    (s : Bool) (q : Point) :
    signal x M.d s q ↔ Emit x M.d s
      (sendAt (hit M.d s j) M.d s i (Dwell.delay M j) 1) q := by
  have y := Dwell.waitBounds g l
  have t : tap x (waitAt (hit M.d s j) M.d s i (Dwell.delay M j)).pos=true :=
    (delayBit f s l (present i) y.1 y.2.1).mpr ⟨rfl,e⟩
  have r := rows (k:=Dwell.delay M j-1) f g l e s q (by omega)
  rw [Nat.sub_add_cancel y.1] at r
  rw [r,←waitHigh t,waitAt,quiet (by intro i y;cases y)]

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
