import Rule30.CouplerStripeSelectBankVoteEastIndexProgram
import Rule30.CouplerStripeSelectBankVoteEastIndexDecode

/-! A serial read of the moving pair detects complete
agreement. The physical marker and slot encode the first difference.
On equality the selected answer is the independent terminal bit
complemented by the ordinary gate. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Index
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required

variable {x y : Row} {j k n : Nat} {p : Point} {w r : Nat → Bool} {c : Bool}

def Full (y : Row) (p : Point) (n : Nat) :=
  ∀t : Nat,t<p.slot+1+n → Depth.waiting (right y (p.tick*4)) t=true

theorem full (m : Link y (p.tick*4) (target p k).slot (target p k).side)
    (v : Winner w r (2*n) k) :
    Full y p n ↔ Match w r (2*n) := by
  rw [←equal v,←terminal p v.range]
  have b := v.range
  have l : (target p k).slot≤p.slot+1+n := by simp only [target];omega
  constructor
  · intro d
    by_cases e : (target p k).slot=p.slot+1+n
    · exact e
    have g := d _ (by omega : (target p k).slot<p.slot+1+n)
    rw [m.scan.stop] at g
    contradiction
  exact fun e t u => m.scan.early t (by omega)

theorem last (p : Point) (n : Nat) :
    Depth.slot (target p (2*n)).slot=stop p n := by
  rw [depth,stop]
  congr 1
  omega

theorem response (a : Loaded y j p w r n c)
    (m : Link y (p.tick*4) (target p k).slot (target p k).side)
    (v : Winner w r (2*n) k) (e : Match w r (2*n)) :
    Bridge.output y j (target p k) 0=(!c) := by
  have b := (equal v).mpr e
  subst k
  have z := m.answer
  rw [Depth.data,last,a.2] at z
  exact z

theorem write (h : Seed x j) (g : Bridge.Ready x p)
    (u : Shared (Depth.slot p.slot+1) y x) (m : Route.Next y j p (target p k)) :
    Bridge.output y j (target p k) 0=right y (p.tick*4+1) (Depth.slot (target p k).slot) :=
  Route.receive h (Route.east g u) m.toPass

end Rule30.WriteChain.Select.Bank.Vote.East.Index
