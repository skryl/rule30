import Rule30.CouplerStripeSelectBankVoteEastIndexResponse

/-! All answers of the supplied word have been delivered
before the first candidate. Its actual accepted receiver has the
index and terminal response of the priority operation. -/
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

structure Run (x y : Row) (j i n : Nat) (p : Point) (w r : Nat → Bool)
    (k : Nat) (c : Bool) : Prop where
  history : Route.Archive x y j i
  sender : Route.At y j i p
  active : Link y p.tick p.slot p.side
  source : Chain y j (Depth.slot p.slot) (Bridge.first p)
  data : Loaded y j p w r n c
  answers : ∀u : Nat,u<2*n → Bridge.output y j p u=w u
  arrived : ∀u : Nat,u≤2*n+1 → Bridge.date y j p u<p.tick*3
  priority : Winner w r (2*n) k
  marker : Bridge.marker (target p k)=place p k
  first : Route.Next y j p (target p k)
  accepted : Route.At y j (i+1) (target p k)
  scan : Link y (p.tick*4) (target p k).slot (target p k).side
  equal : Full y p n ↔ Match w r (2*n)
  slot : (target p k).slot=p.slot+1+n ↔ Match w r (2*n)
  reads : Match w r (2*n) → Bridge.output y j (target p k) 0=(!c)
  actual : Bridge.output y j (target p k) 0=right y (p.tick*4+1) (Depth.slot (target p k).slot)
  continues : Chain y j (Depth.slot (target p k).slot) (Bridge.first (target p k))

variable {x y z : Row} {j i n k m : Nat} {p : Point} {w : Nat → Bool} {c : Bool}

theorem execute (h : Seed x j) (a : Route.At x j i p) (l : Strip.cutoff (2*n+1)≤i)
    (f : Bridge.Reference z x p (p.tick*4) (2*n)) (g : Patch x y p.slot m)
    (b : Loaded y j p w (Bridge.output z j p) n c)
    (v : Winner w (Bridge.output z j p) (2*n) k) :
    Run x y j i n p w (Bridge.output z j p) k c := by
  have s := Flow.outside g
  have r := Route.ready a
  have d := difference b v
  obtain ⟨arch,go,sel⟩ := decode h a s l f v.range d
  obtain ⟨src,_,dates,_⟩ := Strip.uniform h a l y s
  have w : Link y (p.tick*4) (target p k).slot (target p k).side :=
    Route.scan h (Route.east r s) go.ready
  exact ⟨arch,Route.stable h a s,src,Route.chain h r g p,b,fun _ u => value b u,
    dates,v,marker p k,go,sel,w,full w v,(terminal p v.range).trans (equal v),
    response b w v,write h r s go,Route.chain h r g _⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Index
