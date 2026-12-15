import Rule30.TwoSixStream

/-!
Finite register words suffice for every time. The working state
of one sweep consists of a fixed mode and two base-six digits.
The output label is determined by the old label and first digit.
-/
namespace Rule30.Two.Six.Finite
variable {Q : Type}

abbrev Record (Q : Type) := Q × List Nat

def initial (c : Config Q) : Record Q := (c.pc,input c.x c.y)

def step (p : Q → Instr Q) (z : Record Q) : Record Q :=
  let u := select z.1 (data z.2 0) (p z.1)
  (u.1,sweep u.2 0 z.2)

def stopped (p : Q → Instr Q) (z : Record Q) := p z.1=.halt

def view (z : Record Q) : State Q := ⟨z.1,data z.2⟩

theorem read (c : Config Q) : view (initial c)=encode c := by
  simp [view,initial,Six.initial,encode]

theorem tick (p : Q → Instr Q) (z : Record Q) : view (step p z)=next p (view z) := by
  simp only [view,step,next,output]

theorem trajectory (p : Q → Instr Q) (z : Record Q) (k : Nat) :
    view (iterateSource (step p) z k)=iterateSource (next p) (view z) k ∧
    (iterateSource (step p) z k).2.length=z.2.length+k := by
  induction k generalizing z with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (step p z)
    rw [iterateSource,iterateSource,a,b,tick]
    simp only [step,length,true_and]
    omega

theorem record (p : Q → Instr Q) (c : Config Q) (k : Nat) :
    let z := iterateSource (step p) (initial c) k
    let u := iterateSource (Two.step p) c k
    z.1=u.pc ∧ data z.2=digit (Prime.pack u.x u.y) ∧
    Allowed z.2 ∧ z.2.length=c.x+c.y+1+k := by
  obtain ⟨a,b⟩ := trajectory p (initial c) k
  rw [read,Six.trajectory] at a
  simp only [view,encode,State.mk.injEq] at a
  simp only [initial,width] at b
  exact ⟨a.1,a.2,digits a.2,b⟩

theorem equivalent (p : Q → Instr Q) (c : Config Q) :
    Halts (Two.step p) (Two.stopped p) c ↔ Halts (step p) (stopped p) (initial c) := by
  apply exists_congr
  intro k
  rw [stopped,(record p c k).1]
  rfl

end Rule30.Two.Six.Finite
