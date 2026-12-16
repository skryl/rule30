import Rule30.CouplerFitTriple

/-! Even the complete forward upper ray after the selected
clearance cannot resolve the equal-width triple on all inputs.
The restricted receiver can compare the Trail family exactly. -/
namespace Rule30.Coupler.Corridor.Fit
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 420000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)
open ForwardLoom.Bobbin (blank offset tip)
open ForwardLoom.Bobbin.Fifo (scan children sweep birth printedAt)
open HiddenTile.Ivy.Fifo (table tick)
local notation "cursor" => ForwardLoom.Bobbin.Fifo.phase
open Trail (rankAt)

def future (j e : Nat) : Nat → Nat → Bool := fun t i =>
  run (q.stream e) t (q.tap j+↑i+↑t)

theorem impossible (n j floor c : Nat) (large : 3*(25*n+26)≤j)
    (read : (Nat → Nat → Bool) → Prop) :
    ¬∀ v : Word,v.length=5 → ∃ s,Initial j floor c (age n v) s ∧
      (read (future j (age n v+s)) ↔ Stops (block n v)) := by
  intro h
  obtain ⟨s,a,e⟩ := h low rfl
  obtain ⟨t,b,f⟩ := h mid rfl
  obtain ⟨u,d,g⟩ := h high rfl
  apply midLives n
  apply f.mp
  rcases collision n large a b d with v|v
  · rw [←v];exact e.mpr (lowEnds n)
  rw [v]
  exact g.mpr (highEnds n)

theorem preserved (w : Word) (r s t i : Nat) :
    let j := rankAt (index w)+1
    future j (launch 0 w+s) t i=run (view w r s) t (q.tap j+↑i+↑t) := by
  let j := rankAt (index w)+1
  have g : ∀ k≥q.tap j, q.stream (launch 0 w+s) k=view w r s k :=
    fun k h => (retained w r s k h).symm
  exact Ruler.same g t _ (by omega : q.tap j≤q.tap j+↑i)

theorem obstruction (r : Nat) :
    Stops (load [false,false]) ∧
    ¬Column.detects ((code r).row (load [false,false])) ∧
    ¬Stops (load [true,true]) ∧
    ¬Column.detects ((code r).row (load [true,true])) := by
  refine ⟨⟨23,rfl⟩,?_,?_,?_⟩
  · rw [localClock];decide +kernel
  · rintro ⟨t,h⟩
    exact ForwardLoom.Bobbin.Logic.forever t h
  rw [localClock];decide +kernel

end Rule30.Coupler.Corridor.Fit
