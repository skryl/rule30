import Rule30.QueueVetoFrontRoute

/-! A common sender for both placements. Put the prepared
Canal strictly below the chosen cut. Nothing on or above
the cut changes, on any subsequent moving row. -/
namespace Rule30.QueueVeto.Frontier
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)

variable (p : Route) (w : Word) (b : Bool)

def station := Copper.port (p w b).ray (p w b).tick
def site := station p w b-41*↑(links w.length)
def bare := Copper.plug (stage w b) (p w b).ray (p w b).tick
def start := Copper.place (bare p w b) (site p w b)
def contact := run (start p w b) (p w b).tick
def report := (p w b).tick+(72+129*links w.length)
def point (t : Nat) (i : Int) := i+↑t-site p w b

theorem location : site p w b+origin w.length=station p w b+31 := by
  unfold site origin
  omega

theorem align : point p w b (p w b).tick (p w b).ray=origin w.length := by
  have h := location p w b
  unfold station Copper.port at h
  unfold point
  omega

theorem retains (i : Int) (l : (p w b).ray≤i) : bare p w b i=stage w b i :=
  Copper.upper _ _ _ _ _ l

theorem kept : Retains w b (bare p w b) :=
  fun _ l => retains p w b _ (Int.le_trans (p w b).below l)

theorem staged (t : Nat) (i : Int) (l : (p w b).ray≤i) :
    frame (bare p w b) (beginAt w b+t) i=frame (train w b) t i := by
  rw [Ruler.same (retains p w b) _ _ l,Ruler.add,installed]

theorem observe (t : Nat) (i : Int) :
    run (start p w b) t (point p w b t i)=frame (bare p w b) t i := by
  rw [start,Copper.translate,point,frame]
  congr 1
  omega

theorem surface (t : Nat) (i : Int) (l : (p w b).ray≤i) :
    run (start p w b) (base w b+t) (point p w b (base w b+t) i)=frame (pulse w b) t i := by
  rw [observe,base,Nat.add_assoc,staged _ _ _ _ i l,Ruler.add,pulse]

theorem liveRead :
    run (start p w b) (activation w b) (point p w b (activation w b) (pin w b))=bit w b := by
  rw [observe]
  exact active w b (kept p w b)

theorem signal :
    Coupler.Panel (run (bare p w b) (p w b).tick) (station p w b) ∧
    run (bare p w b) (p w b).tick (station p w b+31)=bit w b := by
  obtain ⟨a,e⟩ := Copper.fit (stage w b) (p w b).ray (p w b).tick
  exact ⟨a,e.trans (p w b).output⟩

theorem value : contact p w b (origin w.length)=bit w b := by
  rw [contact,start,Copper.translate,location]
  exact (signal ..).2

theorem stationary :
    (fixed w b).tick=15*power w.length-entry w b ∧
    site fixed w b= -739*↑(power w.length)-↑(entry w b)-31 := by
  obtain ⟨a,g⟩ := blind w b
  unfold site station Copper.port links
  omega

end Rule30.QueueVeto.Frontier
