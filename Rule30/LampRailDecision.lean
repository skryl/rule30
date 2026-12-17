import Rule30.LampRailPhase

/-!
One opening per relevant pass. Every alarm after initialization
uses a changed first input, its opposite at the other input and
a fresh one on the middle cell two ticks later.
-/
namespace Rule30.Quick.LampRail
open LampTwice (Output)
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11000

/-- Read just sites three through five at the start of the pass. -/
def date (u : Row) :=
  if u 3 && (u 4 || u 5) then 1 else if u 3 || (u 4 || u 5) then 5 else 3

def source (u : Row) := run u (date u)
def request (u : Row) := armed (source u) (date u) ((source u) 5)
def report (u : Row) := request u && (source u 1 ^^ source u 5)
def testAt (u : Row) (a b c : Bool) := trial (source u) (date u) a b c

structure Meeting (u : Row) : Prop where
  start : Gate (source u) (date u)
  before : run u (date u-1) 1=u 1
  after : source u 1=(!u 1)
  real : Output (run u 7) (report u=true)
  unique : ∀ t, openAt (run u t) t → t=date u

variable {u : Row} {x t : Nat}

theorem meeting (h : Ready x) (e : required x=true) : Meeting (row x) := by
  have l := valid x
  have p := scheduled h e
  have d : date (row x)=slot x := rfl
  have q := (open_iff h l).mpr p
  have b : slot x<8 := by unfold phase at l;omega
  have g : Gate (source (row x)) (date (row x)) := (recognized h q).2.1
  have a := (LampRail.unique h l p).1
  refine ⟨g,?_,?_,?_,?_⟩
  · rw [d,h.partial _ (by omega)];exact a.1
  · rw [source,d,h.partial _ (by omega)];exact a.2
  · have k := g.real
    rw [source,←run_add,show date (row x)+(7-date (row x))=7 by omega] at k
    exact k
  intro t z
  exact ((LampRail.unique h l p).2 t z.1 ((open_iff h z.1).mp z)).symm

theorem Meeting.fires (p : Meeting u) :
    alarm.fires (run u 15) ↔ report u=true := by
  have v := p.real.alarm
  rwa [←run_add] at v

def Decision (u : Row) := Meeting u ∧ report u=true

theorem decision (h : Ready x) (p : mark (Quick.next x)=true) : Decision (row x) := by
  have a := meeting h (show required x=true by rw [required,p,Bool.or_true])
  exact ⟨a,a.fires.mp ((h.readout _).mpr ⟨rfl,p⟩)⟩

/-- Both original input values differ. Site one has changed from the
previous register. Site three is zero immediately before the XOR write. -/
theorem Decision.values (p : Decision u) :
    source u 1=(!u 1) ∧ source u 5=u 1 ∧
    step (source u) 2=(!u 1) ∧ step (source u) 3=false ∧ step (source u) 4=u 1 ∧
    run (source u) 2 3=true ∧ request u=true := by
  have a := p.1.after
  have b := (Bool.and_eq_true _ _).mp p.2
  have r := b.2
  rw [a] at r
  have e : source u 5=u 1 :=
    (show ∀ v w : Bool, ((!v) ^^ w)=true → w=v by decide) _ _ r
  have k := p.1.start.meet (source u 1) (source u 5)
  dsimp only at k
  rw [realInputs,a,e] at k
  rw [e] at r
  exact ⟨a,e,k.1,k.2.1,k.2.2.1,k.2.2.2.trans r,b.1⟩

/-- If only the first input is varied, the alarm depends on exactly
what is left in the XOR cell two ticks later. A forced one restores
the hit even when the first input has been reversed. -/
theorem Decision.mediate (p : Decision u) (a c : Bool) :
    Output (testAt u a (u 1) c) (c=true) := by
  have k := p.values.2.2.2.2.2.2
  rw [request,p.values.2.1] at k
  exact (p.1.start.table a (u 1) c).iff (by rw [k,Bool.true_and])

theorem Gate.output (p : Gate u t) (a b : Bool) :
    Output (run (inputs u a b) (7-t)) ((armed u t b && (a ^^ b))=true) := by
  have e := p.table a b (a ^^ b)
  have k := (p.meet a b).2.2.2
  have l := p.visible.1
  rw [trial,receiver,←k,LampHop.keep,←run_add,show 2+(5-t)=7-t by unfold phase at l;omega] at e
  rw [k] at e
  exact e

/-- Replacing the first site by its previous value or flipping the
second input alone suppresses the alarm. Either replacement advances
the next instruction by eight ticks. -/
theorem Decision.changed (p : Decision u) :
    let v := source u
    let early := 7-date u
    Output (run (LampHop.set v 1 (run u (date u-1) 1)) early) False ∧
    Output (run (LampHop.set v 5 (!v 5)) early) False ∧
    Output (run u 7) True := by
  have a := p.1.start.output (u 1) (source u 5)
  have b := p.1.start.output (source u 1) (!source u 5)
  have z : inputs (source u) (u 1) (source u 5)=LampHop.set (source u) 1 (u 1) :=
    LampHop.keep (LampHop.set (source u) 1 (u 1)) 5
  rw [z] at a
  rw [inputs,LampHop.keep] at b
  dsimp only
  rw [p.1.before]
  refine ⟨a.iff ?_,b.iff ?_,p.1.real.iff (iff_true_intro p.2)⟩
  · simp [p.values.2.1]
  simp [p.values.1,p.values.2.1]

end Rule30.Quick.LampRail
