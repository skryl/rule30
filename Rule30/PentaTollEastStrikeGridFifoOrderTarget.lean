import Rule30.PentaTollEastStrikeGridFifoOrderJob

/-! The first two generated sweeps may still distinguish U from V.
After them the tape is a sequence of U blocks, or a final string of
zeros, possibly empty. This is a theorem about the cyclic source. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 680

def firstBits (w : Word) := out false w
def firstPhase (w : Word) := turn false w
def secondBits (w : Word) := out (firstPhase w) (firstBits w)
def secondPhase (w : Word) := turn (firstPhase w) (firstBits w)
def residual (w : Word) := out (secondPhase w) (secondBits w)
def lastBits (w : Word) := if secondPhase w then residual w else []
def transcript (w : Word) := w ++ firstBits w ++ secondBits w ++ lastBits w
def finalTape (w : Word) := if secondPhase w then [] else residual w
def finalPhase (w : Word) := turn (secondPhase w) (lastBits w)
def verdict (w : Word) := !secondPhase w && (secondBits w).any id

theorem regular (w : Word) : Even (secondBits w) := second false w (firstPhase w)

theorem pathToEnd (w : Word) : Walk false w (transcript w) (finalPhase w) (finalTape w) := by
  have a : Walk false w w (firstPhase w) (firstBits w) := sweep false w
  have b : Walk (firstPhase w) (firstBits w) (firstBits w) (secondPhase w) (secondBits w) :=
    sweep _ _
  have t : Walk (secondPhase w) (secondBits w) (secondBits w) (secondPhase w) (residual w) := by
    have g := sweep (secondPhase w) (secondBits w)
    rwa [(regular w).phase] at g
  rw [transcript]
  apply compose (compose (compose a b) t)
  rw [finalTape,finalPhase,lastBits]
  cases e : secondPhase w
  · exact .stop _ _
  have d : (residual w).any id=false := by
    rw [residual,e]
    exact (regular w).drains
  have z := sweep true (residual w)
  rwa [silent _ d] at z

theorem counted (u : Word) : (u.any id=true ↔ 0<u.count true) := by
  simp [List.count_pos_iff]

theorem dead (w : Word) : verdict w=false ↔ finalTape w=[] := by
  rw [verdict,finalTape,residual]
  cases e : secondPhase w
  · rw [(regular w).output]
    simp [List.eq_nil_iff_length_eq_zero,widths,block,U]
    rw [←List.count_pos_iff]
    omega
  simp

theorem active (w : Word) (h : verdict w=true) :
    finalPhase w=false ∧ ∃n,0<n ∧ finalTape w=copies U n := by
  rw [verdict,Bool.and_eq_true,Bool.not_eq_true'] at h
  rw [finalPhase,lastBits,finalTape,residual,h.1]
  simp only [Bool.false_eq_true,if_false,turn,(regular w).output]
  exact ⟨trivial,_,(counted _).mp h.2,rfl⟩

theorem split (w : Word) : finalTape w=[] ∨
    (finalPhase w=false ∧ ∃n,0<n ∧ finalTape w=copies U n) := by
  cases h : verdict w
  · exact .inl ((dead w).mp h)
  exact .inr (active w h)

theorem paired (b : Bool) (v : Word) : firstPhase (b::v)=turn true v := rfl

theorem common (b : Bool) (v : Word) :
    secondPhase (b::v)=turn (turn true v) (out true v) := by
  rw [secondPhase,paired,firstBits,out,turnAppend]
  have a (r : Bool) : turn r (put false b)=r := by cases b <;> cases r <;> rfl
  rw [a]
  rfl

theorem optional (b : Bool) (v : Word) :
    secondBits (b::v)=(if b then out (turn true v) U else []) ++
      out (turn true v) (out true v) := by
  rw [secondBits,paired,firstBits,out,outAppend]
  cases b <;> cases turn true v <;> rfl

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
