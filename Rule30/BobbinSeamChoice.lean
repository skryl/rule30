import Rule30.BobbinSeamClock
import Rule30.BobbinSeamGrowth

/-! At the generated decision, changing only the head reverses the outcome in all four cases. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

open HiddenTile.Ivy.Fifo (Word line)

variable {w w' : Word} {t : Nat} {x y z C : Tape} {p q : Digit} {j k m n : Nat}

def lag : Nat → Nat
  | 0 => 446
  | 1 => 246
  | _ => 40

def tailTurns (n : Nat) : Nat := if n=1 then 12 else 0

theorem low (a : line source w t=false::suffix n) (p : phase t=3) : Pops.Growing w := by
  apply Ripe.growing (t:=t) (k:=tailTurns n)
  rw [read,a,p]
  unfold Ripe
  match n with
  | 0 | 1 => decide +kernel
  | _+2 =>
    change Ripe (turns (scan 3 (false::suffix 2)) 0)
    unfold Ripe
    decide +kernel

theorem high (a : line source w t=true::suffix n) (p : phase t=3) :
    line source w (t+lag n)=[] := by
  apply look.shift (d:=3) (fuel:=20) p a
  match n with
  | 0 | 1 => decide +kernel
  | _+2 =>
    change look 20 3 (lag 2) (true::suffix 2)=some []
    decide +kernel

theorem lastHigh (a : line source w t=true::suffix n) (p : phase t=3) :
    line source w (t+(lag n-1))≠[] := by
  have e : look 20 3 (lag n-1) (true::suffix n)=some [false] := by
    match n with
    | 0 | 1 => decide +kernel
    | _+2 =>
      change look 20 3 (lag 2-1) (true::suffix 2)=some [false]
      decide +kernel
  rw [look.shift (d:=3) p a e]
  decide

theorem firstEmpty (a : line source w t=true::suffix n) (p : phase t=3) (i : Nat) :
    line source w i=[] ↔ t+lag n≤i := by
  have z : 0<lag n := by
    match n with
    | 0 | 1 => decide
    | _+2 => exact (by decide : 0<40)
  constructor
  · intro e
    by_cases c : t+lag n≤i
    · exact c
    have h := blank w i (t+(lag n-1)-i) e
    rw [Nat.add_sub_of_le (by omega)] at h
    exact False.elim (lastHigh a p h)
  intro l
  have b := blank w (t+lag n) (i-(t+lag n)) (high a p)
  rwa [Nat.add_sub_of_le l] at b

theorem live (g : Pops.Growing w) (i : Nat) : line source w i≠[] := by
  intro e
  apply g.live i
  rw [read,e];rfl

theorem choice (b : Bool) (a : line source w t=b::suffix n) (p : phase t=3) :
    ((∃ j,line source w j=[]) ↔ b=true) ∧
      (b=false → Pops.Growing w) ∧ (b=true → line source w (t+lag n)=[]) := by
  cases b with
  | false =>
    exact ⟨iff_of_false (fun ⟨j,e⟩ => live (low a p) j e) (by decide),
      fun _ => low a p,fun e => False.elim (Bool.false_ne_true e)⟩
  | true => exact ⟨iff_of_true ⟨_,high a p⟩ rfl,fun e => by contradiction,fun _ => high a p⟩

theorem answer (a b : Bool) :
    ((∃ j,line source (input a b) j=[]) ↔ (a ^^ b)=true) ∧
      ((a ^^ b)=false → Pops.Growing (input a b)) ∧
      ((a ^^ b)=true → line source (input a b) (tick+lag (a.toNat+b.toNat))=[]) :=
  choice (a ^^ b) (observed a b) rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
