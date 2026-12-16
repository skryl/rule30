import Rule30.ForwardLoomB75PulseStation
import Rule30.DoubleRelayBobbinTrackThree

namespace Rule30.ForwardLoom.B75.Pulse
set_option Elab.async false

open DoubleRelay.Bobbin.Track

def report (x : Row) (t : Nat) :=
  pop (run x t) ∧ pop (run x (t+80)) ∧ pop (run x (t+160))
def rings (x : Row) := ∃t,report x t

variable {x : Row}

theorem Ready.report (h : Ready x) (t : Nat) :
    Pulse.report x t ↔ ∃j,t=8*j+7 ∧ high x j ∧ high x (j+10) ∧ high x (j+20) := by
  rw [Pulse.report,h.exact,h.exact,h.exact]
  constructor
  · rintro ⟨⟨j,e,a⟩,⟨k,d,b⟩,⟨l,f,c⟩⟩
    rw [show k=j+10 by omega] at b
    rw [show l=j+20 by omega] at c
    exact ⟨j,e,a,b,c⟩
  rintro ⟨j,g,a,b,c⟩
  exact ⟨⟨j,g,a⟩,⟨j+10,by omega,b⟩,⟨j+20,by omega,c⟩⟩

theorem Ready.unclocked (h : Ready x) :
    rings x ↔ ∃j,high x j ∧ high x (j+10) ∧ high x (j+20) := by
  constructor
  · rintro ⟨t,g⟩
    obtain ⟨j,_,a⟩ := (h.report t).mp g
    exact ⟨j,a⟩
  rintro ⟨j,a⟩
  exact ⟨8*j+7,(h.report _).mpr ⟨j,rfl,a⟩⟩

/-- A serializer is still required. This interface imposes no condition
on the traffic following exhaustion. -/
def Serial {q : CTS.Program} (x : Row) (c : CTS.Config q) :=
  ∀ j,(iterateSource CTS.next c j).tape≠[] → (high x j ↔ High c j)

variable {q : CTS.Program} {c : CTS.Config q}

theorem Serial.matching (a : Serial x c) (j : Nat) (e : High c j) : high x j := by
  have g : (iterateSource CTS.next c j).tape≠[] := by
    intro u
    rw [High,u] at e
    contradiction
  exact (a j g).mpr e

theorem Serial.equivalent (h : Ready x) (a : Serial x c)
    (complete : Halts CTS.next CTS.halted c ↔ ∃j,Triple c j) :
    rings x ↔ ∃j,Triple c j := by
  rw [h.unclocked]
  constructor
  · rintro ⟨j,b,d,e⟩
    by_cases z : Halts CTS.next CTS.halted c
    · exact complete.mp z
    have l (k : Nat) : (iterateSource CTS.next c k).tape≠[] := fun u => z ⟨k,u⟩
    exact ⟨j,(a _ (l _)).mp b,(a _ (l _)).mp d,(a _ (l _)).mp e⟩
  rintro ⟨j,b,d,e⟩
  exact ⟨j,a.matching _ b,a.matching _ d,a.matching _ e⟩

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem fixed (h : Ready x)
    (a : Serial x (CTS.initial Fixed.source (Fixed.input p s))) :
    rings x ↔ Halts (Two.step p) (Two.stopped p) s := by
  have e := Fixed.signal p s
  exact (a.equivalent h ((Fixed.correct p s).trans e.symm)).trans e

theorem binary (h : Ready x)
    (a : Serial x (CTS.initial (Binary.source p) (Binary.input p s))) :
    rings x ↔ Halts (Two.step p) (Two.stopped p) s := by
  have e := Binary.signal p s
  exact (a.equivalent h ((Binary.correct p s).trans e.symm)).trans e

end Rule30.ForwardLoom.B75.Pulse
