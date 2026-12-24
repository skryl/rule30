import Rule30.CouplerStripeBridgePassage

/-! The first write updates a value already present on its
strand. Its pin is an incoming counter digit. The second write
uses that physical result as its own pin. -/
namespace Rule30.WriteChain.Bridge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Forge (focus)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def stamp (s k : Nat) := s+tick k
def written (s k : Nat) := RawCounter.target k (stamp s k+1)

structure Track (y : Row) (n s : Nat) : Prop where
  ready : Counter.start (width n)≤s
  copy : ∀d : Nat,∀j : Int,2*↑d≤j+2 → j≤limit n →
    run y d (3-↑d+j)=ray Counter.one (s+d) j

structure Write (y : Row) (s k : Nat) : Prop where
  pass : Pass y k
  old : before y k=RawCounter.source k (stamp s k)
  incoming : pin y k=RawCounter.target k (stamp s k)
  new : result y k=written s k

theorem atContact {x : Row} {n a b : Nat} (h : Loaded x n a b) :
    Track (focus x b) n (epoch n+(a+b)) := by
  refine ⟨by have := bounds n;omega,?_⟩
  intro d j l r
  rw [focus,Forge.shifted,Forge.shift,←run_add,
    show port b+(3-↑d+j)=port b+3-↑d+j by omega,h.contact _ _ l r,
    phase,Nat.add_assoc (epoch n)]

variable {y : Row} {n s k : Nat}

theorem Track.write (h : Track y n s) (l : k<width n) : Write y s k := by
  have e := embedded l
  have g := geometry k
  have p := bounds n
  have q := h.ready
  have t : Counter.ready k≤s+tick k := by omega
  have a : run y (tick k) (atSite k+1)=false := by
    rw [show atSite k+1=3-↑(tick k)+(↑(Counter.tap k)-1) by omega,
      h.copy _ _ (by omega) (by omega)]
    exact (Counter.clock k).guard t
  have b : run y (tick k+1) (atSite k)=false := by
    rw [show atSite k=3-↑(tick k+1:Nat)+(↑(Counter.tap k)-1) by omega,
      h.copy _ _ (by omega) (by omega)]
    exact (Counter.clock k).guard (show Counter.ready k≤s+(tick k+1) by omega)
  refine ⟨uses a b,?_,?_,?_⟩
  · rw [before,g.2.2,h.copy _ _ (by omega) (by omega)]
    rfl
  · rw [pin,show atSite k+2=3-↑(tick k)+↑(Counter.tap k) by omega,
      h.copy _ _ (by omega) (by omega)]
    rfl
  rw [result,show atSite k+1=3-↑(tick k+1:Nat)+↑(Counter.tap k) by omega,
    h.copy _ _ (by omega) (by omega),←Nat.add_assoc]
  rfl

theorem laneWrite (k : Nat) :
    atSite k+1=↑(tick k+1:Nat)+2+↑(lane k) ∧
    atSite k=↑(tick k+2:Nat)+↑(lane k) := by unfold atSite;omega

end Rule30.WriteChain.Bridge
