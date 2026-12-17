import Rule30.BobbinLogicRate
import Rule30.TwoCM

/-! On a single compiled nonhalting CM2 orbit, every direct recording
by the original five rules has arbitrarily late commands which must
span arbitrarily many real high pops. No bound on the zero gaps or
on the timing function is imposed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
open HiddenTile.Ivy.Fifo (Word line tick)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false

/-- Count actual high heads in a raw command interval. -/
def fee (w : Word) (t : Nat) := if (line source w t).head?=some true then 1 else 0
def paid (w : Word) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => paid w t n+fee w (t+n)

theorem paid.le (w : Word) (t n : Nat) : paid w t n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [paid,fee];split <;> omega

theorem fee.shift (w : Word) (t : Nat) :
    Shift (read w t).ones (read w (t+1)).ones (fee w t) := by
  rw [fee]
  cases h : line source w t with
  | nil =>
    rw [read,read,tick,h]
    exact Shift.refl []
  | cons b xs =>
    cases b
    · rw [read,read,tick,h,phase.add]
      exact Shift.refl _
    have e := advance (t:=t) (m:=0) (w:=w) (v:=xs) h
    rw [e.2.2]
    exact Shift.pop _ (by rw [e.1];simp)

theorem paid.shift (w : Word) (t n : Nat) :
    Shift (read w t).ones (read w (t+n)).ones (paid w t n) := by
  induction n with
  | zero => exact Shift.refl _
  | succ n ih => exact ih.trans (fee.shift w (t+n))

variable {P : Word} {x : CTS.Config (Shape.table P)}
  {u : Word} {f : Nat → Layout} {clock : Nat → Nat}

/-- The physical installation may use arbitrary zero gaps and a delay.
Only the ordered high residues at the chosen dates are constrained.
Even the write phase is unobserved. -/
structure Recording (x : CTS.Config (Shape.table P)) (u : Word)
    (f : Nat → Layout) (clock : Nat → Nat) : Prop where
  finite : ∃pool : List Layout,∀i,f i∈pool
  faithful : ∀i,(f i).distinct
  dates : ∀i,clock i≤clock (i+1)
  displays : ∀i,(read u (clock i)).ones=shown x f i

def cost (u : Word) (clock : Nat → Nat) (i : Nat) :=
  paid u (clock i) (clock (i+1)-clock i)

theorem Recording.shift (h : Recording x u f clock) (i : Nat) :
    Shift (shown x f i) (shown x f (i+1)) (cost u clock i) := by
  have e := paid.shift u (clock i) (clock (i+1)-clock i)
  rw [Nat.add_sub_of_le (h.dates i),h.displays,h.displays] at e
  exact e

theorem Recording.late (h : Recording x u f clock) (live : Heavy P x) (p : P≠[])
    (start budget : Nat) : ∃i,start≤i ∧ budget<cost u clock i ∧ clock i+budget<clock (i+1) := by
  obtain ⟨_,formats⟩ := h.finite
  obtain ⟨i,d,e⟩ := live.unbounded p formats h.faithful _ h.shift start budget
  have g : cost u clock i≤clock (i+1)-clock i := paid.le ..
  exact ⟨i,d,e,by omega⟩

def input (p : Two.CM.Table) (s : Two.CM.State) :=
  Fixed.beginState (Two.CM.program p) (Two.CM.start p s)

theorem heavyCM (p : Two.CM.Table) (s : Two.CM.State) (live : ¬Two.CM.Terminates p s) :
    Heavy Fixed.P (input p s) :=
  universal _ _ (fun a => live ((Two.CM.partialRun p s).mp ((Two.CM.correct p s).mp a)))

/-- The encoders, their finite number, all dates, and the five-rule
input may be chosen separately for each single source instance. -/
theorem cm (p : Two.CM.Table) (s : Two.CM.State) (live : ¬Two.CM.Terminates p s)
    (h : Recording (P:=Fixed.P) (input p s) u f clock) (start budget : Nat) :
    ∃i,start≤i ∧ budget<cost u clock i ∧ clock i+budget<clock (i+1) :=
  h.late (heavyCM p s live) Fixed.nonempty start budget

theorem example3 (y : Nat)
    (h : Recording (P:=Fixed.P) (input Two.CM.example3 ⟨0,0,y⟩) u f clock) (start budget : Nat) :
    ∃i,start≤i ∧ budget<cost u clock i ∧ clock i+budget<clock (i+1) :=
  cm _ _ (fun a => Nat.lt_irrefl 0 ((Two.CM.example3_result 0 y).mp a)) h start budget

end Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
