import Rule30.PentaInputTap

/-! Actual Tern taps, an external unit-speed line with erasures,
and the stationary receiving cell. This retains Tern's external
feedback copies and the final external transport. -/
namespace Rule30.Penta.Slant.Difference.Input
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 4096

def keep (a permit : Bits) : Bits := fun k => a k && permit k
def Reliable (permit : Bits) := ∃ n,∀ k,n≤k → permit k=true

def link : Line := Lab.route Universal.program (Tern.alphabet Universal.size)
def visits (p : Two.CM.Table) (σ : Two.CM.State) :=
  Tern.play Universal.program (Tern.alphabet Universal.size) (Triad.instanceFor p σ)
def sender (p : Two.CM.Table) (σ : Two.CM.State) : Film :=
  Lab.clocked Universal.program (Tern.alphabet Universal.size) (visits p σ)
def emitted (p : Two.CM.Table) (σ : Two.CM.State) : Bits := fun k =>
  sender p σ (link.send k) (link.source k)
def receiver (p : Two.CM.Table) (σ : Two.CM.State) (permit : Bits) :=
  link.board (keep (emitted p σ) permit)

variable (p : Two.CM.Table) (σ : Two.CM.State) (permit : Bits)

theorem raw : emitted p σ=Tern.signal p σ :=
  Lab.supplied (Tern.actual Universal.program (Tern.alphabet Universal.size)
    (Triad.instanceFor p σ))

theorem copy (k : Nat) :
    receiver p σ permit (link.admit k) 179=
      (sender p σ (link.send k) (link.source k) && permit k) :=
  link.contact _ k

theorem accepted :
    alarm (receiver p σ permit) ↔ ∃k,Tern.signal p σ k=true ∧ permit k=true := by
  rw [receiver,raw,Line.delivered]
  simp only [keep,Bool.and_eq_true]

theorem sound (e : alarm (receiver p σ permit)) : Two.CM.Terminates p σ := by
  obtain ⟨k,a,_⟩ := (accepted p σ permit).mp e
  exact (Tern.universal _ _).mp ⟨k,a⟩

theorem retry (h : Reliable permit) :
    alarm (receiver p σ permit) ↔ Two.CM.Terminates p σ := by
  refine ⟨sound _ _ _,fun e => ?_⟩
  obtain ⟨n,b⟩ := h
  obtain ⟨k,l,v⟩ := (Tern.recurrent p σ).mpr e n
  exact (accepted _ _ _).mpr ⟨k,v,b k l⟩

theorem universal :
    alarm (receiver p σ (fun _ => true)) ↔ Two.CM.Terminates p σ :=
  retry _ _ _ ⟨0,fun _ _ => rfl⟩

theorem silent (e : ¬Two.CM.Terminates p σ) :
    ∀ t,receiver p σ permit t (-7)=beat t := by
  have no := mt (sound p σ permit) e
  rw [receiver,Line.board,Plan.exact] at no
  exact (Plan.rhythm _ _).mpr no

theorem firstReport {k : Nat} (h : firstHigh (keep (Tern.signal p σ) permit) k) :
    firstEnd (receiver p σ permit) (link.admit k+1224) := by
  rw [receiver,raw]
  exact link.timing _ h

end Rule30.Penta.Slant.Difference.Input
