import Rule30.CouplerStripeSelectBankVoteEastIndexResult

/-! At every selected address require delivery through the
payload and at least one neighbor. A nondecreasing function of the
slot can request a further overlap, even one growing without bound. -/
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

structure Span where
  extra : Nat → Nat
  monotone : ∀a b : Nat,a≤b → extra a≤extra b

def short : Span := ⟨fun _ => 0,fun _ _ _ => Nat.le_refl _⟩
def wide : Span := ⟨id,fun _ _ l => l⟩

def gap (p q : Point) := 2*(q.slot-p.slot)
def offset (w : Span) (q : Point) := w.extra q.slot
def last (w : Span) (p q : Point) := gap p q+offset w q
def edge (w : Span) (q : Point) := place q (offset w q)

structure Pass (x : Row) (j : Nat) (w : Span) (p q : Point) : Prop where
  ready : Bridge.Ready x q
  timed : Route.Timed p q
  grows : p.slot<q.slot
  prior : Bridge.date x j p (last w p q+1)<q.tick

structure Next (x : Row) (j : Nat) (w : Span) (p q : Point) : Prop extends Pass x j w p q where
  earliest : ∀r,Pass x j w p r → q.tick≤r.tick

inductive At (x : Row) (j : Nat) (w : Span) : Nat → Point → Prop
  | start {p : Point} (a : Bridge.Ready x p) (f : Scale x p.tick) : At x j w 0 p
  | step {i : Nat} {p q : Point} (u : At x j w i p) (v : Next x j w p q) :
      At x j w (i+1) q

variable {x : Row} {j n i : Nat} {p q : Point} {w : Span}

theorem linked (v : Pass x j w p q) : Route.Pass x j p q := by
  have e : Bridge.pair p q+1≤last w p q+1 := by
    unfold Bridge.pair last gap
    omega
  exact ⟨v.ready,v.timed,v.grows,Nat.lt_of_le_of_lt (Bridge.monotone x j p e) v.prior⟩

theorem sameSite (l : p.slot<q.slot) (n : Nat) :
    place p (gap p q+n)=place q n := by
  rw [Bridge.level,Bridge.level]
  unfold gap
  omega

theorem atEdge (l : p.slot<q.slot) (w : Span) : place p (last w p q)=edge w q :=
  sameSite l _

theorem forward (w : Span) (l : p.slot≤q.slot) : offset w p≤offset w q :=
  w.monotone _ _ l

theorem deeper (w : Span) (l : p.slot<q.slot) : edge w q+2≤edge w p := by
  have e := forward w (Nat.le_of_lt l)
  rw [edge,edge,Bridge.level,Bridge.level]
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Relay
