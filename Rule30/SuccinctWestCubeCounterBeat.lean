import Rule30.SuccinctWestCubeCounterFrame
import Rule30.GridRevisitMajorityHigherScanBreak

/-! Common handoff phase for both signed operations. The moving clock
takes two ordinary steps. At the next step the emitted bit is precisely
q. At this instant the six sites immediately west of it are independent
of q. The entire eastern half beyond the bit never depended on q. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six
open Rule30.Grid.Revisit.Majority.Higher.Lever.Sweep
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxHeartbeats 8600000
set_option maxRecDepth 14000
attribute [local irreducible] Rule30.run

def data (up q : Bool) (b : Fin 4) := Transport.pulse 29 25 (state up q b)
def pair (up q : Bool) (b : Fin 4) (t : Nat) :=
  ((evolve (data up q b) t).testBit (124-2*t),
    (evolve (data up q b) t).testBit (125-2*t))

variable {x : Row} {o : Int} {up q : Bool} {b : Fin 4}

theorem atSite (h : Register x o up q b) (t : Nat) (l : t≤59) :
    Patch.read (run x (30552+t)) (o+30611+↑(59-t:Nat))=pair up q b t := by
  unfold Patch.read pair data
  rw [run_add,←Transport.probe (checkpoint h) (by decide) _ _ (by omega),
    ←Transport.probe (checkpoint h) (by decide) _ _ (by omega),
    show o-6+30552+↑t+↑(124-2*t:Nat)=o+30611+↑(59-t:Nat) by omega,
    show o-6+30552+↑t+↑(125-2*t:Nat)=o+30611+↑(59-t:Nat)+1 by omega]

theorem beats (h : Register x o up q b) :
    ¬Patch.Break (run x 30608) (o+30614) ∧ ¬Patch.Break (run x 30609) (o+30613) ∧
    (Patch.Break (run x 30610) (o+30612) ↔ q=true) ∧
    Patch.read (run x 30611) (o+30611)=(q,false) := by
  have v : ∀up q b,pair up q b 56=(true,false) ∧ pair up q b 57=(false,false) ∧
      pair up q b 58=(false,true) ∧ pair up q b 59=(q,false) := by decide +kernel
  obtain ⟨b0,b1,b2,b3⟩ := v up q b
  have r0 := (atSite h 56 (by decide)).trans b0
  have r1 := (atSite h 57 (by decide)).trans b1
  have r2 := (atSite h 58 (by decide)).trans b2
  have r3 := (atSite h 59 (by decide)).trans b3
  rw [show o+30611+↑(59-56:Nat)=o+30614 by omega,show 30552+56=30608 by decide] at r0
  rw [show o+30611+↑(59-57:Nat)=o+30613 by omega,show 30552+57=30609 by decide] at r1
  rw [show o+30611+↑(59-58:Nat)=o+30612 by omega,show 30552+58=30610 by decide] at r2
  rw [show o+30611+↑(59-59:Nat)=o+30611 by omega,show 30552+59=30611 by decide] at r3
  unfold Patch.Break
  rw [←run_add,←run_add,←run_add,show 30608+1=30609 by decide,
    show 30609+1=30610 by decide,show 30610+1=30611 by decide,
    show o+30614-1=o+30613 by omega,show o+30613-1=o+30612 by omega,
    show o+30612-1=o+30611 by omega,r0,r1,r2,r3]
  cases q <;> decide +kernel

theorem output (h : Register x o up q b) : run x 30611 (o+30611)=q :=
  congrArg Prod.fst (beats h).2.2.2

theorem side (h : Register x o up q b) (i : Nat) (l : i<6) :
    run x 30611 (o-6+30611+↑i)=(evolve (data up false b) 59).testBit i := by
  have a : ∀up q b,∀i : Fin 6,(evolve (data up q b) 59).testBit i.val=
      (evolve (data up false b) 59).testBit i.val := by decide +kernel
  rw [show 30611=30552+59 by decide,run_add,
    show o-6+30611+↑i=o-6+30552+↑(59:Nat)+↑i by omega,
    Transport.probe (checkpoint h) (by decide) _ _ (by omega)]
  exact a up q b ⟨i,l⟩

end Rule30.Succinct.West.Wave.Cube.Counter.Six
