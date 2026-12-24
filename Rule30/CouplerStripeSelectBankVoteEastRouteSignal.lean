import Rule30.CouplerStripeSelectBankVoteEastRouteSelection

/-! A common pair of signs for the last OR. The actual
update uses the neighboring cells. The source for a successful
branch agrees with this one-tick output. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Route
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Bridge (Point marker place pair localOr)

variable {x y : Row} {j n : Nat} {p q r : Point}

def Signs (x : Row) (j : Nat) (p q : Point) (a b : Bool) :=
  ∀y,Above y x q → localOr y q.tick p (pair p q)=
    Rise.combine (Bridge.output y j p (pair p q)) (Bridge.output y j p (pair p q+1)) a b

theorem signs (v : Pass x j p q) : ∃a b,Signs x j p q a b := by
  obtain ⟨z,f,r,s⟩ := Flow.setTwo x (place p (pair p q)) q.tick false false
  refine ⟨Bridge.output z j p (pair p q),Bridge.output z j p (pair p q+1),?_⟩
  intro y u
  have a : Shared (place p (pair p q)+1) y z :=
    fun i l => (above v u i l).trans (Flow.outside f i l).symm
  rw [show place p (pair p q)-1=place p (pair p q+1) from (Flow.nextSite _ _).symm] at r
  exact Bridge.signed a s r j

theorem gate (v : Pass x j p q) (y : Row) :
    right y (q.tick+1) (Depth.slot q.slot)=
      (right y q.tick (Depth.slot q.slot) ^^ localOr y q.tick p (pair p q)) := by
  rw [←(aligned v).2.2]
  exact Bridge.nextBit ..

theorem scan (h : Seed x j) (s : Shared (-14) y x) (a : Bridge.Ready y r) :
    Link y r.tick r.slot r.side := by
  change Visit y r.tick r.slot r.side at a
  have c := clock (x:=y) (y:=x) (fun i l => (s i l).symm) a.tick
  have w : Frame (right y r.tick) :=
    fun i l e => (s.after _ i l).trans (frame h c _ l e)
  exact linked (East.scan w a.size a.gap)

theorem chain (h : Seed x j) (g : Bridge.Ready x p) (f : Patch x y p.slot n)
    (r : Point) : Chain y j (Depth.slot r.slot) (Bridge.first r) := by
  have m := h.size
  have l := Flow.negative r.slot
  have be := Flow.inherits (beacon h) (east g (Flow.outside f)) (by omega)
  obtain ⟨_,e⟩ := patchEdge h f
  exact proceeds be (by omega) e _

theorem receive (h : Seed x j) (s : Shared (-14) y x) (v : Pass y j p r) :
    Bridge.output y j r 0=right y (r.tick+1) (Depth.slot r.slot) := by
  have e := scan h s v.ready
  have b : Bridge.output y j r 0=(!right y r.tick (Depth.slot r.slot)) := e.answer
  rw [b,gate v,(trigger v v.ready (Nat.le_refl _)).mp rfl,Bool.xor_true]

end Rule30.WriteChain.Select.Bank.Vote.East.Route
