import Rule30.QueueDialChaseTrip

/-! All samples under one moving pair. At the fixed echo date only
the side of the selected cell and the phase of the parked pair matter.
No elapsed time since the mismatch is used to schedule the echo. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase
open Pulse (Word)
open Ruler (frame)
open Gauge (root rear age rail)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 500000

def reference (z side : Nat) := Flare.bit (77-2*↑z-↑side)

theorem period (z side : Nat) : reference (z+143) side=reference z side := by
  unfold reference
  apply Flare.same
  omega

variable (p : CTS.Program) (w : Word)

def check (n m : Nat) :=
  let t := scan p w n+m/2
  run ((Bearing.code p).row w) t (position p w t-↑(m%2:Nat)) != expected (base p w n) m

def result (n side : Nat) :=
  let t := scan p w n+Gauge.front p w n*4
  run ((Bearing.code p).row w) t (position p w t-↑side) == reference (base p w (n+1)) side

theorem sample (n i m : Nat) (g : i<8*Gauge.front p w n)
    (a : base p w (n+1)=base p w n+i/2) (l : m≤i) :
    check p w n m =
      probe (base p w n) (frame ((Bearing.code p).row w) (scan p w n)) m := by
  have u : min (base p w (n+1)) (base p w n+m/2)=base p w n+m/2 := by omega
  dsimp only [check]
  rw [world,interval p w n (m/2) (by omega),u]
  congr 2 <;> omega

theorem returned (n i : Nat) (g : i<8*Gauge.front p w n)
    (a : base p w (n+1)=base p w n+i/2) :
    result p w n (i%2)=
      echo (base p w n) i (frame ((Bearing.code p).row w) (1+age p w n+Gauge.front p w n*8)) := by
  have u : min (base p w (n+1)) (base p w n+Gauge.front p w n*4)=base p w (n+1) := by omega
  have k : ray (base p w n) i= -1-2*↑(base p w (n+1))-↑(i%2:Nat) := by
    unfold ray;omega
  dsimp only [result]
  rw [interval p w n _ (Nat.le_refl _),u,echo,k,frame,rail,reference,
    show scan p w n+Gauge.front p w n*4=1+age p w n+Gauge.front p w n*8 by unfold scan;omega]
  congr 2 <;> omega

/-- i names the first physical mismatch. The probe stops there, and
at the end of the eighth lap the selected side reports the live head. -/
theorem physical (n : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v) :
    ∃i,i<8*Gauge.front p w n ∧ base p w (n+1)=base p w n+i/2 ∧
      (∀m<i,check p w n m=false) ∧ check p w n i=true ∧ result p w n (i%2)=b := by
  have a := (listen p w n b v e b _).mpr ⟨rfl,rfl⟩
  rw [Gauge.physical,read,←Ruler.add,←Ruler.add] at a
  obtain ⟨i,g,l,f,k⟩ := a
  refine ⟨i,l,k,?_,?_,(returned p w n i l k).trans f.symm⟩
  · intro m q
    rw [sample p w n i m l k (Nat.le_of_lt q)]
    exact g.2.1 m q
  rw [sample p w n i i l k (Nat.le_refl _)]
  exact g.2.2 l

theorem onTime (n : Nat) :
    scan p w n+Gauge.front p w n*4≤1+age p w (n+1) := by
  have := gap p w n
  unfold scan;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase
