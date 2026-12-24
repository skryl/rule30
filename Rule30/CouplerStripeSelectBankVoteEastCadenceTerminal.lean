import Rule30.CouplerStripeSelectBankVoteEastCadenceWord

/-! On the following twentyfold clock the first differing
answer is the marker of the actual next scan. A full match reaches
the independent terminal payload. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Cadence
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

def phase (q : Point) : Point := ⟨q.tick*5,q.slot,q.side⟩
def destination (q : Point) (k : Nat) := Index.target (phase q) k

variable {x y z : Row} {j s m n k : Nat} {q : Point}

theorem phaseReady (h : Seed x j) (a : Bridge.Ready x q) : Bridge.Ready x (phase q) :=
  odd h (show Visit x q.tick q.slot q.side from a) 2

theorem appointment (a : Pick x s m q) : (phase q).tick*4=tick s (m+1) := by
  rw [step,←a.time]
  simp only [phase]
  omega

theorem spot (q : Point) (k : Nat) : Bridge.marker (destination q k)=place q k :=
  Index.marker (phase q) _

theorem target (h : Seed x j) (a : Pick x s m q)
    (u : Shared (Depth.slot q.slot+1) y x)
    (f : Bridge.Reference z x q (tick s (m+1)) (2*n))
    (l : k≤2*n) (d : Bridge.Diff y z j q k) :
    Pick y s (m+1) (destination q k) := by
  have v : Bridge.Reference z y q (tick s (m+1)) (2*n) :=
    ⟨fun r e => (f.1 r e).trans (u r e).symm,f.2⟩
  obtain ⟨b,e⟩ := (Bridge.difference v j l).mp d
  rw [←appointment a] at b e
  exact ⟨Index.scan h (phaseReady h a.ready) u b e,appointment a⟩

theorem launch (h : Seed x j) (a : Pick x s m q)
    (u : Shared (Depth.slot q.slot+1) y x)
    (b : Pick y s (m+1) (destination q k)) :
    Link y (tick s (m+1)) (destination q k).slot (destination q k).side := by
  have f := Route.scan h (Route.east a.ready u) b.ready
  rwa [b.time] at f

theorem first (q : Point) (k : Nat) :
    Depth.slot (destination q k).slot=place q (2*(k/2)+2) :=
  Index.depth (phase q) k

end Rule30.WriteChain.Select.Bank.Vote.East.Cadence
