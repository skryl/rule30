import Rule30.SuccinctWestCubeFourRead
import Rule30.GridRevisitMajorityHigherScanBreak

/-! A finite instance of the Grid moving-pair clock on the period-67
packet. With the three controls high, the first two beats are ordinary.
Breaking the next beat is equivalent to the stationary alarm. -/
namespace Rule30.Succinct.West.Wave.Cube.Four.Clock
open Rule30.Grid.Revisit.Majority.Higher.Lever.Sweep
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Transport
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 13000
attribute [local irreducible] Rule30.run

def before (k : Nat) := 17152*k
def Start (x : Row) (q : Bool) := View 26 25 x (-75) (seed true true true q)
def data (q : Bool) := pulse 26 25 (seed true true true q)

variable {x : Row} {k : Nat} {q : Bool}

theorem beginAt (h : Ready x k true true true q) : Start (run x (before k)) q := by
  have l : ∀q,Loop 26 25 1 (fun _ => seed true true true q) := by unfold Loop;decide +kernel
  have b := cruise h (by decide) (l q) rfl (32*k)
  rw [show left k-10+↑(536*1*(32*k):Nat)= -75 by unfold left date;omega,
    show 536*1*(32*k)=before k by unfold before;omega] at b
  exact b

def pair (q : Bool) (t : Nat) :=
  ((evolve (data q) t).testBit (9-2*t),(evolve (data q) t).testBit (9-2*t+1))

theorem atSite (h : Start x q) (t : Nat) (b : t≤3) :
    Patch.read (run x t) (-66-↑t)=pair q t := by
  unfold Patch.read pair data
  rw [←probe h (by decide) _ _ (by omega),←probe h (by decide) _ _ (by omega),
    show -75+↑t+↑(9-2*t:Nat)= -66-↑t by omega,
    show -75+↑t+↑(9-2*t+1:Nat)= -66-↑t+1 by omega]

theorem beats (h : Start x q) :
    ¬Patch.Break x (-66) ∧ ¬Patch.Break (run x 1) (-67) ∧
    (Patch.Break (run x 2) (-68) ↔ q=false) ∧
    Patch.read (run x 3) (-69)=(!q,false) := by
  have b : ∀q,pair q 0=(true,true) ∧ pair q 1=(false,false) ∧
      pair q 2=(false,true) ∧ pair q 3=(!q,false) := by decide +kernel
  obtain ⟨b0,b1,b2,b3⟩ := b q
  have r0 : Patch.read x (-66)=(true,true) := by
    have a := (atSite h 0 (by decide)).trans b0
    rw [Rule30.run] at a
    exact a
  have r1 : Patch.read (run x 1) (-67)=(false,false) := (atSite h 1 (by decide)).trans b1
  have r2 : Patch.read (run x 2) (-68)=(false,true) := (atSite h 2 (by decide)).trans b2
  have r3 : Patch.read (run x 3) (-69)=(!q,false) := (atSite h 3 (by decide)).trans b3
  unfold Patch.Break
  rw [←run_add,←run_add,show 1+1=2 by decide,show 2+1=3 by decide,
    show (-66:Int)-1= -67 by decide,show (-67:Int)-1= -68 by decide,
    show (-68:Int)-1= -69 by decide,r0,r1,r2,r3]
  cases q <;> decide +kernel

theorem reports (k : Nat) (q : Bool) :
    let x := board k true true true q
    Patch.Break (run (run x (before k)) 2) (-68) ↔ Dock.alarm.eventually x := by
  dsimp only
  rw [(beats (beginAt (launch k true true true q))).2.2.1,(nand k true true true q).1]
  rfl

end Rule30.Succinct.West.Wave.Cube.Four.Clock
