import Rule30.CouplerFitBoard

/-! On the installed trajectory the full band clears precisely
at eligible strobes. The first such choice has no earlier substitute
after the length-only threshold, even if arbitrary data are permitted. -/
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

def view (w : Word) (r s : Nat) : Row := fun i =>
  run (row w r) (q.P*s) (center w r+i+↑(q.P*s:Nat))

def good (w : Word) (r d s : Nat) :=
  threshold (index w) r≤length d ∧ length d=q.P*s ∧
    q.clear (rankAt (index w)+1) (view w r s)=true

variable (w : Word) (r : Nat)

theorem band (s : Nat) :
    q.clear (rankAt (index w)+1) (view w r s)=true ↔
    step (index w)∣launch 0 w+s := by
  rw [step,←q.reset,Queue.Panel.clear,Queue.Panel.clear,q.band,q.band]
  constructor
  · intro h i l g
    rw [←retained w r s i (Int.le_of_lt l)]
    exact h i l g
  intro h i l g
  exact (retained w r s i (Int.le_of_lt l)).trans (h _ l g)

theorem aligned (d s : Nat) :
    good w r d s ↔ Legal (index w) (launch 0 w) r d s := by
  rw [good,band,Bobbin.period];rfl

theorem earliest :
    good w r (depth w r) (duration w r) ∧
    ∀ d s, good w r d s → depth w r≤d ∧ duration w r≤s :=
  ⟨(aligned w r _ _).mpr (selected (size w).2 r),
    fun d s h => least (size w).2 (size w).1 ((aligned w r d s).mp h)⟩

theorem eligible (d s : Nat) (t : length d=q.P*s) :
    good w r d s ↔ ∃ k,s=duration w r+step (index w)*(33*k) := by
  rw [aligned]
  rw [Bobbin.period] at t
  exact schedule (size w).2 (size w).1 t

theorem raw (k : Nat) :
    let n := index w
    let s := duration w r+step n*(33*k)
    view w r s (q.tap (rankAt n+1))=
      decide ((multiple n (launch 0 w) r+33*k)%2=1) := by
  dsimp only
  have g := (enough (index w) (launch 0 w) r (size w).2).2
  rw [view,retained _ _ _ _ (Int.le_refl _),←Nat.add_assoc,duration,g,←Nat.mul_add,step,
    q.active]

theorem selectedBit : run (row w r) (length (depth w r)) (pin (depth w r))=
    decide (multiple (index w) (launch 0 w) r%2=1) := by
  have z := raw w r 0
  dsimp only at z
  rw [Nat.mul_zero,Nat.mul_zero,Nat.add_zero,Nat.add_zero,view,center,
    ←(valid w r).2,Terminal.ray,Int.sub_add_cancel,Int.sub_add_cancel] at z
  exact z

theorem opposite :
    view w r (duration w r+step (index w)*33) (q.tap (rankAt (index w)+1))≠
      run (row w r) (length (depth w r)) (pin (depth w r)) := by
  have z := raw w r 1
  dsimp only at z
  rw [Nat.mul_one] at z
  rw [z,selectedBit]
  simp only [ne_eq,decide_eq_decide]
  omega

end Rule30.Coupler.Corridor.Fit
