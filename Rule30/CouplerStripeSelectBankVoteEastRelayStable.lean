import Rule30.CouplerStripeSelectBankVoteEastRelayPath

/-! At and beyond the final two transmitted cells the
initial data are unrestricted. Even the first eligible time is
unchanged when these data vary. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

variable {x y : Row} {j i : Nat} {p q r : Point} {w : Span}

def Tail (w : Span) (q : Point) (y x : Row) := Shared (edge w q+1) y x

theorem slot (u : Tail w q y x) : Shared (Depth.slot q.slot+1) y x :=
  fun r e => u r (by unfold edge place Flow.site;omega)

theorem sender (l : p.slot<q.slot) (u : Tail w q y x) : Tail w p y x :=
  fun r e => u r (by have := deeper w l;omega)

theorem strict (l : p.slot<q.slot) (u : Tail w q y x) :
    Shared (place p (last w p q)+1) y x := by
  rw [atEdge l]
  exact u

theorem unchanged (v : Pass x j w p q) (u : Tail w q y x) :
    Pass y j w p q := by
  have e := Bridge.sameSchedule (strict v.grows u) j
  refine ⟨Route.keep v.ready (slot u),v.timed,v.grows,?_⟩
  rw [e.2 _ (Nat.le_refl _)]
  exact v.prior

theorem stableNext (h : Seed x j) (g : Bridge.Ready x p) (v : Next x j w p q)
    (u : Tail w q y x) : Next y j w p q := by
  refine ⟨unchanged v.toPass u,?_⟩
  intro r b
  let f : Point := ⟨r.tick,q.slot,q.side⟩
  have a : Bridge.Ready x f := Route.sameTick (q:=q) (r:=r) h g (linked v.toPass) b.timed
  have e := Route.fixed b.ready (Route.keep a (slot u)) (show r.tick=f.tick from rfl)
  have d := Bridge.sameSchedule (strict v.grows u) j
  have l : Bridge.date x j p (last w p q+1)<r.tick := by
    rw [←d.2 _ (Nat.le_refl _)]
    have z : q.slot=r.slot := (congrArg Point.slot e).symm
    have m := b.prior
    unfold last gap offset at m ⊢
    rw [z]
    exact m
  exact v.earliest f ⟨a,b.timed,v.grows,l⟩

theorem stable (h : Seed x j) (a : At x j w i p) (u : Tail w p y x) : At y j w i p := by
  induction a with
  | start a f =>
    exact .start (Route.keep a (slot u)) (Route.scale (Route.east a (slot u)) f)
  | step a v ih =>
    exact .step (ih (sender v.grows u)) (stableNext h (ready a) v u)

end Rule30.WriteChain.Select.Bank.Vote.East.Relay
