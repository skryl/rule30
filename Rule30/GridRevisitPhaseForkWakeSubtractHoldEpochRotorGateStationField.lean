import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateProgram
import Rule30.HiddenFollowPhaseRest

/-!
A simpler eastern stock for a fixed underflow detector. The 272-site
plate is fed directly by an infinite periodic sequence of short rest
sections. Each section is ten phases ahead of its western neighbor.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station
open HiddenTile (Strip tick)
open HiddenFollow.Phase (Border eff pair)
open HiddenFollow.Phase.Rest (body Quiet)
open Ruler (frame)
set_option maxHeartbeats 2600000
set_option maxRecDepth 4200

def phase (n : Nat) := 19+10*n
def place (j : Int) (n : Nat) := j+272+246*↑n
def block (j i : Int) := (i-(j+272)).toNat/246

def field (j : Int) : Row := fun i =>
  if i<j+272 then (Table.layer 25).testBit (i-j).toNat
  else (body (phase (block j i))).testBit ((i-(j+272)).toNat%246)

def Field (x : Row) (j : Int) (t : Nat) :=
  Strip x j 272 (Table.layer (25+t)) ∧
  ∀n,Strip x (place j n) 246 (body (phase n+t))

variable {x : Row} {j : Int} {t : Nat}

theorem Field.load (h : ∀i,j≤i → x i=field j i) : Field x j 0 := by
  constructor
  · intro i l
    rw [h _ (by omega),field,if_pos (by omega),show (j+↑i-j).toNat=i by omega]
  intro n i l
  rw [h _ (by unfold place;omega),field,if_neg (by unfold place;omega),block,
    show (place j n+↑i-(j+272)).toNat=246*n+i by unfold place;omega,
    show (246*n+i)/246=n by omega,show (246*n+i)%246=i by omega,Nat.add_zero]

theorem periodic (i : Int) (l : j+272≤i) : field j (i+4182)=field j i := by
  rw [field,if_neg (by omega),field,if_neg (by omega),body,body,
    show phase (block j (i+4182))%34=phase (block j i)%34 by unfold phase block;omega,
    show (i+4182-(j+272)).toNat%246=(i-(j+272)).toNat%246 by omega]

theorem Field.border (h : Field x j t) (n : Nat) :
    Border x (place j n) (phase n+t+24) := by
  rw [←Int.add_sub_cancel (place j n) 246]
  apply Quiet.west
  rw [Quiet,Int.add_sub_cancel]
  exact h.2 n

theorem Field.next (h : Field (frame x t) j t) : Field (frame x (t+1)) j (t+1) := by
  constructor
  · obtain ⟨q,z,e⟩ := (h.border 0).small
    have z0 : Strip (frame x t) (j+272) 2 q.val := by
      simpa only [place,Int.natCast_zero,Int.mul_zero,Int.add_zero] using z
    have w : Strip (frame x t) (j+272-↑(272:Nat)) 272 (Table.layer (25+t)) := by
      rw [show j+272-↑(272:Nat)=j by omega]
      exact h.1
    have p : eff q.val=Table.drive (25+t) := by
      rw [e,Table.drive,show phase 0+t+24=18+(25+t) by unfold phase;omega]
    have b := Table.stable (25+t)
    have a := (HiddenTile.Pace.join w z0 b.1).next.trim (by omega : 272≤272+2-2) (b.2.2 q p)
    rw [show j+272-↑(272:Nat)=j by omega,show 25+t+1=25+(t+1) by omega] at a
    exact a
  intro n
  have a : Quiet (frame x t) (place j (n+1)) (phase n+t) := by
    rw [Quiet,show place j (n+1)-246=place j n by unfold place;omega]
    exact h.2 n
  have b := (h.border (n+1)).rephase (q:=phase n+t) (by unfold phase;omega)
  have d := a.next b
  rw [Quiet,show place j (n+1)-246=place j n by unfold place;omega,Nat.add_assoc] at d
  exact d

theorem Field.forever (h : Field x j 0) (n : Nat) : Field (frame x n) j n := by
  induction n with
  | zero => rwa [Ruler.origin]
  | succ n ih => exact ih.next

theorem Field.supply (h : Field x j 0) : Supply x j := by
  intro t i _
  refine ⟨Table.layer (25+i),?_,(Table.stable (25+i)).2.1⟩
  intro r l
  exact (h.forever i).1 r (by omega)

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station
