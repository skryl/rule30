import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualVariation

/-!
A nonperiodic sequence of observed decisions from one fixed periodic
program with constant multiplier. The theorem concerns visits of the
moving read heads. It makes no fixed-site assertion.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

open Flow.Paths (Point tap)

variable {i a b : Nat}

/-- Extract the finite decisions and the signed pulse train solely from
the observed orbit. The public result is one selected raw bit. -/
def ReadBit (x : Row) (G d n : Nat) (z : Bool) :=
  ∃p,Visit x G d n p ∧
    let y := Flow.Relay.move x p
    ∃k j t,opening y G k ∧ command y G k j ∧
      First (fun w => tap y (probe G d (action d j) (k%d) k w)) t ∧
      tap x (Flow.Paths.join p (flag G d (action d j) (k%d) k t))=z

theorem sampled {M : Machine} {G : Nat} {x : Row}
    (h : Room M G) (f : Live x M G i) (n : Nat) (z : Bool) :
    ReadBit x G M.d n z ↔ sign M (iterateSource M.next i n)=z := by
  let j := iterateSource M.next i n
  constructor
  · rintro ⟨p,w,k,c,t,v,s,l,b⟩
    have y := (invariant h.1 f ((sameVisits h f).mp w)).2
    have e := (found h.1 y).mp v
    subst k
    have q := (issued h.1 y).mp s
    subst c
    rw [(order M _).1] at l b
    have u := raw h y
    have a := (earliest u.1).mp l
    subst t
    rw [←absolute,u.2] at b
    exact b
  intro e
  obtain ⟨p,w,_,y,_⟩ := always h f n
  have r := raw h y
  refine ⟨p,w,j,opcode M j+1,count M j,(found h.1 y).mpr rfl,(issued h.1 y).mpr rfl,?_,?_⟩
  · rw [(order M _).1]
    exact (earliest r.1).mpr rfl
  rw [←absolute,(order M _).1]
  exact r.2.trans e

def series (i : Nat) := loaded grain 5 i

theorem signalAt (i n : Nat) (z : Bool) :
    ReadBit (series i) 5 2 n z ↔ bitAt i n=z :=
  sampled (space true) (seed _ _ i) n z

theorem variation (l : 4≤i) (h : a<b) :
    ∃k u v, ReadBit (series i) 5 2 (a+k) u ∧
      ReadBit (series i) 5 2 (b+k) v ∧ u≠v := by
  obtain ⟨k,e⟩ := aperiodic l h
  exact ⟨k,_,_,(signalAt ..).mpr rfl,(signalAt ..).mpr rfl,e⟩

theorem unlimited (l : 4≤i) (n : Nat) :
    ∃p, Visit (series i) 5 2 n p ∧
      Live (Flow.Relay.move (series i) p) grain 5 (valueAt i n) ∧ i+n≤valueAt i n := by
  obtain ⟨p,w,_,f,_⟩ := always (space true) (seed _ _ i) n
  exact ⟨p,w,f,minimum l n⟩

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
