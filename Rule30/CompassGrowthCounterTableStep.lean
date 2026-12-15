import Rule30.CompassGrowthCounterTableRewind

/-!
After one physical tick, the observer starts from just the resulting
finite row. It uses a table lookup and arithmetic to choose another
sampling date. No sites are changed on an ordinary trajectory.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
open Ruler (frame add)
open Scale.Fresh (Ready)

variable {k : Nat} (p : Program k)

def report (v : Window) := read p (prior p v)

def alarm (v : Window) :=
  match p (report p v).pc with
  | .halt => bit p v
  | _ => false

def relay (v : Window) := update p (report p v) (bit p v)
def travel (v : Window) := waitFor p v.data v.width (relay p v)
def resume (v : Window) := launch p v.data v.width (relay p v)

def cost (u : Window) := 1+travel p (post u)
def follow (u : Window) := resume p (post u)

theorem physical (u : Window) : (follow p u).data=frame u.data (cost p u) := by
  rw [cost,add]
  rfl

theorem padding (v : Window) (a : Ready v.data (-↑v.width)) {n : Nat}
    (l : v.width≤n) :
    let v' : Window := ⟨v.data,n⟩
    bit p v'=bit p v ∧ report p v'=report p v ∧
      alarm p v'=alarm p v ∧ travel p v'=travel p v ∧ resume p v'=resume p v := by
  have e : (Window.mk v.data n).width=v.width := measured a l
  dsimp only
  simp [bit,report,prior,alarm,travel,resume,relay,port,e]

variable {p} {u : Window} {c : State k}

theorem Holds.select (h : Holds p c u) (b : Bool) :
    let v := setBit p u b
    Ready v.data (-↑v.width) ∧ report p v=c ∧ bit p v=b ∧
      (alarm p v=true ↔ Two.stopped p c ∧ b=true) ∧
      relay p v=update p c b ∧
      pulse k v.width (total (relay p v))<travel p v ∧
      Holds p (update p c b) (resume p v) := by
  let v := setBit p u b
  obtain ⟨l,_,e,_,g⟩ := h.recovered b
  have a : Ready v.data (-↑v.width) := by rw [show v.width=_ from l];exact h.set_ready b
  have f : report p v=c := g.readout
  have j : bit p v=b := e
  have t : relay p v=update p c b := by rw [relay,f,j]
  refine ⟨a,f,j,?_,t,(duration p a (relay p v)).1,?_⟩
  · change alarm p v=true ↔ _
    rw [alarm,f]
    cases o : p c.pc <;> simp [j,Two.stopped,o]
  change Holds p _ (resume p v)
  rw [←t]
  exact placed p a _

theorem Holds.step (h : Holds p c u) :
    let v := post u
    report p v=c ∧ bit p v=expected p c ∧
      (alarm p v=true ↔ Two.stopped p c) ∧
      relay p v=Two.step p c ∧ 0<cost p u ∧ Holds p (Two.step p c) (follow p u) := by
  have g := h.select (signal p u)
  rw [unchanged,h.written,actual] at g
  obtain ⟨_,e,f,d,t,_,a⟩ := g
  refine ⟨e,f,?_,t,by unfold cost;omega,a⟩
  rw [d]
  exact ⟨And.left,fun z => ⟨z,by simp [expected,show p c.pc=.halt from z,branch]⟩⟩

theorem Holds.advance (h : Holds p c u) :
    0<cost p u ∧ Holds p (Two.step p c) (follow p u) :=
  h.step.2.2.2.2

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
