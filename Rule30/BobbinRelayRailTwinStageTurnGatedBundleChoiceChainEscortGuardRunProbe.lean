import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortGuardRunResult

/-!
The observation rule receives no argument or quotient. It visits one fixed progression after the finite raw trigger and takes the first adjacent pair different from 11.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.GuardRun
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {d i : Nat} {x : Row} {p q : Point}

inductive First (x : Row) (step : Point) : Point → Point → Prop
  | found {p} : guard x p≠(true,true) → First x step p p
  | more {p q} : guard x p=(true,true) → First x step (Flow.Paths.join p step) q →
      First x step p q

theorem walk (u : Nat → Point) (step : Point) (k : Nat)
    (m : ∀j,u (j+1)=Flow.Paths.join (u j) step)
    (l : ∀j<k,guard x (u j)=(true,true)) (t : guard x (u k)≠(true,true)) :
    First x step (u 0) p ↔ p=u k := by
  induction k generalizing u with
  | zero =>
    constructor
    · intro y
      cases y with
      | found _ => rfl
      | more e _ => exact False.elim (t e)
    rintro rfl
    exact .found t
  | succ k ih =>
    have a := l 0 (by omega)
    have y := ih (fun j => u (j+1)) (fun j => m (j+1)) (fun j b => l _ (by omega)) t
    dsimp only at y
    rw [m 0] at y
    constructor
    · intro b
      cases b with
      | found e => exact False.elim (e a)
      | more _ e => exact y.mp e
    exact fun e => .more a (y.mpr e)

def Out (x : Row) (d : Nat) (p : Point) :=
  ∃r : Fin d,∃a b : Fin (Trigger.radix d),Trigger.fires x d r a b ∧
    First x (course (Trigger.width d) d d a) (testAt (Trigger.width d) d r b) p

theorem turns (h : Trigger.Supports M) (g : Fast M) (f : Live x M i)
    (l : ¬M.done i) : Out x M.d p ↔ p=strike M i := by
  obtain ⟨t,u⟩ := route g l
  have y := walk (x:=x) (p:=p) (path M i)
    (course (Trigger.width M.d) M.d M.d (Charged.line M i).a) (i/M.d)
    (stride t u) (fun _ => before h g f l) (by
      rw [atEnd l,hit h g f l]
      cases Trigger.card M (M.next i)==0 <;> decide)
  rw [atEnd l,show path M i 0=testAt _ _ _ _ from origin ..] at y
  constructor
  · rintro ⟨r,a,b,e,w⟩
    obtain ⟨_,e₁,e₂,e₃⟩ := (armed h f r.isLt a.isLt b.isLt).mp e
    rw [e₁,e₂,e₃] at w
    exact y.mp w
  intro a
  have m := Nat.mod_lt i M.pos
  exact ⟨⟨_,m⟩,⟨_,(h i).1⟩,⟨_,(h i).2⟩,
    (armed h f m (h i).1 (h i).2).mpr ⟨l,rfl,rfl,rfl⟩,y.mpr a⟩

end Escort.GuardRun

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
