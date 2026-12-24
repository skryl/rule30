import Rule30.CouplerStripeSelectBankVoteEastRouteSignal
import Rule30.CouplerStripeSelectBankVoteEastRouteArchive

/-! Independent last operands and target on the actual next
selection. A trial keeps all preceding selections and every answer
used to choose them. All edits belong to the initial row. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Route
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Bridge (Point marker place pair localOr)

structure Trial (x y : Row) (j i : Nat) (p q r : Point) (a b c d e : Bool) : Prop where
  patch : Flow.Patch y x (place p (pair p q)) 3
  history : Archive x y j i
  current : At y j i p
  source : Link y p.tick p.slot p.side
  sends : Chain y j (Depth.slot p.slot) (Bridge.first p)
  before : Bridge.Before y x j p (pair p q)
  dates : ∀u : Nat,u≤pair p q+1 → Bridge.date y j p u=Bridge.date x j p u
  delivered : Bridge.date y j p (pair p q+1)<q.tick
  left : Bridge.output y j p (pair p q)=a
  second : Bridge.output y j p (pair p q+1)=b
  target : right y q.tick (Depth.slot q.slot)=c
  control : localOr y q.tick p (pair p q)=Rise.combine a b d e
  writes : right y (q.tick+1) (Depth.slot q.slot)=(c ^^ Rise.combine a b d e)
  chosen : Next y j p r
  destination : At y j (i+1) r
  after : q.tick≤r.tick
  enabled : Rise.combine a b d e=true →
    r.tick=q.tick ∧ r.slot=q.slot ∧ Bridge.output y j r 0=(!c)
  skipped : Rise.combine a b d e=false → q.slot<r.slot
  receiver : Link y r.tick r.slot r.side
  received : Bridge.output y j r 0=right y (r.tick+1) (Depth.slot r.slot)
  restarts : Chain y j (Depth.slot r.slot) (Bridge.first r)

variable {x : Row} {j i : Nat} {p q : Point} {d e : Bool}

theorem trial (h : Seed x j) (a : At x j i p) (v : Next x j p q)
    (m : Signs x j p q d e) (b c z : Bool) :
    ∃y r,Trial x y j i p q r b c z d e := by
  obtain ⟨y,f,l,w,u⟩ := Bridge.pairInput x j p (pair p q) q.tick b c z
  have g := ready a
  have t := v.toPass
  have k := Bridge.patched f
  have top : Above y x q := fun r s => Flow.outside f r (by have := (aligned t).2.2;omega)
  have s := Flow.outside k
  have z' := east g s
  have i' := stable h a s
  obtain ⟨r,n⟩ := advance h g v top k
  obtain ⟨y',e',o⟩ := selects h g v top k n
  obtain ⟨prior,ds⟩ := Bridge.sameSchedule (Flow.outside f) j
  have c' := m y top
  have b' := gate t y
  have value := receive h z' n.toPass
  rw [l,w] at c'
  rw [(aligned t).2.2] at u
  rw [u,c'] at b'
  rw [c'] at o e'
  refine ⟨y,r,f,archive h a s,i',origin h g s,chain h g k _,prior,ds,?_,l,w,u,c',b',
    n,.step i' n,y',?_,o,scan h z' n.ready,value,chain h g k _⟩
  · rw [ds _ (Nat.le_refl _)]
    exact v.reached
  intro en
  obtain ⟨w',u'⟩ := e' en
  exact ⟨w',u',by rw [value,w',u',b',en,Bool.xor_true]⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Route
