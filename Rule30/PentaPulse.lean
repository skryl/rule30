import Rule30.PentaTwinUniversal
import Rule30.PentaTempoBuild

/-! A single five-appendant source and a single clock for all CM2
instances. Every scheduled report is a raw head bit. The binary tag
system continues forever, even after reporting a halt. -/
namespace Rule30.Penta.Pulse
set_option Elab.async false
open HiddenTile.Ivy.Fifo (line)
open DoubleRelay.Bobbin.Universal (program size)
open Twin (Timing mark)

def compile {n : Nat} (p : Counter.Program (Fin n)) : Timing p :=
  Tempo.shape (Twin.alphabet n) Twin.member (Twin.controller p) (Twin.legal p)
    (Twin.output_length p) mark

theorem certified {n : Nat} (p : Counter.Program (Fin n)) :
    20*(compile p).F ≤ (compile p).A :=
  Tempo.shapeWide (Twin.alphabet n) Twin.member (Twin.controller p) (Twin.legal p)
    (Twin.output_length p) mark

def timing := compile program
private def Wide {n : Nat} {p : Counter.Program (Fin n)} (d : Timing p) := 20*d.F ≤ d.A

private theorem applyWide {n : Nat} {p : Counter.Program (Fin n)} (d : Timing p) (h : Wide d) :
    20*d.F ≤ d.A := h

private theorem compileWide {n : Nat} (p : Counter.Program (Fin n)) : Wide (compile p) :=
  certified p

theorem wide : 20*timing.F ≤ timing.A := applyWide timing (compileWide program)

def source := Twin.Universal.table timing
def tick (j : Nat) := Twin.Universal.tick timing j
def input (p : Two.CM.Table) (s : Two.CM.State) := Twin.Universal.cm timing p s

theorem five : source.size=5 := rfl

theorem rules : List.ofFn source.rules =
    [[true,false,false,false,false],[true,false],[true,false,false,false,false],[false],
      Binary.encode timing.P] := rfl

theorem initial_date {n : Nat} {p : Counter.Program (Fin n)} (d : Timing p) :
    Twin.date d 1 0=10*d.F+d.A-7 := by
  simp [Twin.date]

theorem firstTick : tick 0=10*timing.F+timing.A-7 := initial_date timing

theorem nextTick (j : Nat) :
    tick (j+1)=4*tick j+3*(timing.A-10*timing.F+7) :=
  Twin.date_recurrence timing wide j

theorem tick_grows (j : Nat) : tick j < tick (j+1) :=
  Twin.date_grows timing (h:=1) (by decide) j

theorem tick_bound (j : Nat) : j ≤ tick j :=
  Twin.date_bound timing (h:=1) (by decide) j

variable (p : Two.CM.Table) (s : Two.CM.State)

theorem live (t : Nat) : line source (input p s) t ≠ [] :=
  Twin.Universal.live timing (Two.CM.program p) (Two.CM.start p s) t

theorem terminates :
    (∃ j, (line source (input p s) (tick j)).head?=some true) ↔ Two.CM.Terminates p s :=
  Twin.Universal.terminates timing wide p s

theorem retry (service : Nat → Prop) (available : ∀i,∃j,i≤j ∧ service j) (cut : Nat) :
    (∃ j, cut≤j ∧ service j ∧ (line source (input p s) (tick j)).head?=some true) ↔
      Two.CM.Terminates p s :=
  Twin.Universal.cofinal timing wide p s service available cut

theorem permanent :
    (∃ i, ∀ j, i≤j → (line source (input p s) (tick j)).head?=some true) ↔
      Two.CM.Terminates p s :=
  Twin.Universal.permanent timing wide p s

end Rule30.Penta.Pulse
