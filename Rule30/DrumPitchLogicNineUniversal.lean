import Rule30.DrumPitchLogicNineFlow
import Rule30.DrumPitchLogicNineFilm
import Rule30.PentaTollSwiftNine

/-! A fixed transducer and fixed ninefold external return line.
Only finitely many initial high dates depend on the CM2 instance.
The report observer moves and samples once per six blocks. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
open Penta Penta.Toll
open Swift.Nine (fixed)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

variable {Q : Type} {p : Counter.Program Q} {c : Swift.Nine.Code (Triad.Token Q)}
    {s : Two.Config Q} {f : Stream}

theorem Running.detects (h : Running p c s f) (l : Linked p c) :
    (∃i,observe f i=true) ↔ ∃k,Triad.output p s k=true := by
  have z := h.occurrence 0
  simp only [Nat.mul_zero,Nat.zero_le,true_and] at z
  exact z.trans (h.ordered.accepted (h.consistent l))

theorem Running.repeats (h : Running p c s f) (l : Linked p c) :
    (∀n,∃i,n≤i ∧ observe f i=true) ↔ ∃k,Triad.output p s k=true := by
  constructor
  · intro a
    obtain ⟨i,_,e⟩ := a 0
    exact (h.detects l).mp ⟨i,e⟩
  intro a n
  have z := (h.ordered.repeated (h.consistent l)).mpr a n
  obtain ⟨i,b,e⟩ := (h.occurrence n).mpr z
  exact ⟨i,by omega,e⟩

def cards := program fixed (header Universal.program)
def initial (p : Two.CM.Table) (σ : Two.CM.State) := Triad.beginAt (Triad.instanceFor p σ)
def machine (p : Two.CM.Table) (σ : Two.CM.State) :=
  filmFor fixed (header Universal.program) (initial p σ)

theorem stock : Rotor.Front.Pulse.eventuallyRepeats (seed cards) :=
  periodic cards fixed.period fixed.pos (cycle _ _)

theorem linked : Linked Universal.program fixed := fun _ _ => rfl

variable (p : Two.CM.Table) (σ : Two.CM.State)

theorem finite (j : Nat) (h : 2*(fixed.period*(initial p σ).length)≤j) :
    fixed.seedBit (initial p σ) j=false := by
  apply Bool.eq_false_iff.mpr
  intro a
  have := ((fixed.seedBit_iff _ _).mp a).bounds
  omega

theorem running :
    Running Universal.program fixed (Triad.instanceFor p σ) (machine p σ) := filmRuns ..

theorem universal :
    (∃i,observe (machine p σ) i=true) ↔ Two.CM.Terminates p σ :=
  ((running p σ).detects linked).trans (Triad.universal p σ)

theorem recurrent :
    (∀n,∃i,n≤i ∧ observe (machine p σ) i=true) ↔ Two.CM.Terminates p σ :=
  ((running p σ).repeats linked).trans (Triad.universal p σ)

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
