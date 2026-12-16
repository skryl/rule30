import Rule30.DoubleRelayBadgeColumn
import Rule30.DoubleRelayAdmissionReach

/-! A finite phase table of at most four nonempty queues.
The local step obligation is an ordinary pop under the current rule.
A row of the table can represent a very long queue. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

def rule (p : CTS.Program) (i : Nat) := p.rules ⟨i%p.size,Nat.mod_lt _ p.positive⟩

structure Book (p : CTS.Program) where
  word : Nat → State → Word
  move : Nat → State → State
  empty : ∀ i q,word i q=[] ↔ q=0
  pop : ∀ i q, Serial.pop (rule p i) (word i q)=word (i+1) (move i q)

namespace Book

variable {p : CTS.Program} (c : Book p) (q : State)

def program (c : Book p) (i : Nat) : Mealy.Instruction :=
  ⟨fun x => (c.word i x).head?.getD false,c.move i⟩

def state (c : Book p) (q : State) : Nat → State
  | 0 => q
  | i+1 => c.move i (c.state q i)

def initial := CTS.initial p (c.word 0 q)
def source := iterateSource CTS.next (c.initial q)
def input := Badge.input c.program q
def probe := FiveRead.read (run (c.input q))

theorem step (i : Nat) : c.source q (i+1)=CTS.next (c.source q i) := Admission.succ _ _

theorem execute : Execution c.program (c.state q) := fun _ => rfl

theorem tracks (i : Nat) :
    (c.source q i).tape=c.word i (c.state q i) ∧
      ((c.source q i).tape≠[] → (c.source q i).phase.val=i%p.size) := by
  induction i with
  | zero => exact ⟨rfl,fun _ => (Nat.zero_mod _).symm⟩
  | succ i ih =>
    rw [c.step,state,←c.pop,←ih.1]
    cases e : (c.source q i).tape with
    | nil =>
      simp only [CTS.next,e,Serial.pop]
      exact ⟨trivial,fun u => False.elim (u rfl)⟩
    | cons b w =>
      have u := ih.2 (by rw [e];simp)
      have r : p.rules (c.source q i).phase=rule p i :=
        congrArg p.rules (Fin.ext u)
      simp only [CTS.next,e,Serial.pop,r,u,Nat.mod_add_mod]
      exact ⟨trivial,fun _ => trivial⟩

theorem heads (i : Nat) (x : State) :
    value (c.program i).emit x=(c.word i x).head? := by
  have a := c.empty i x
  cases e : c.word i x <;> simp [e] at a <;> simp [program,value,e,a]

theorem events (b : Option Bool) (t : Nat) :
    report b (c.probe q) t ↔
      ∃ i,t=Mealy.date i ∧ (c.source q i).tape.head?=b := by
  have a := (c.execute q).events b t
  change report b (c.probe q) t ↔ _ at a
  simp only [a,c.heads,fun i => (c.tracks q i).1]

theorem alarm (t : Nat) :
    report none (c.probe q) t ↔ ∃ i,t=Mealy.date i ∧ CTS.halted (c.source q i) := by
  simp [c.events,CTS.halted]

theorem correct :
    (∃ t,report none (c.probe q) t) ↔ Halts CTS.next CTS.halted (c.initial q) := by
  simp only [c.alarm]
  exact ⟨fun ⟨_,i,_,l⟩ => ⟨i,l⟩,fun ⟨i,l⟩ => ⟨_,i,rfl,l⟩⟩

theorem first (i : Nat) :
    (report none (c.probe q) (Mealy.date i) ∧
      ∀ t,t<Mealy.date i → ¬report none (c.probe q) t) ↔
    (CTS.halted (c.source q i) ∧ ∀ j,j<i → ¬CTS.halted (c.source q j)) := by
  simp only [c.alarm,Mealy.date]
  constructor
  · rintro ⟨⟨j,e,l⟩,v⟩
    exact ⟨by rwa [show i=j by omega],fun n u h => v _ (by omega : 19698*n+19201<_) ⟨_,rfl,h⟩⟩
  rintro ⟨l,v⟩
  exact ⟨⟨i,rfl,l⟩,fun t u ⟨j,e,h⟩ => v _ (by omega) h⟩

end Book

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
