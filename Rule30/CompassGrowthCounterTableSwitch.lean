import Rule30.CompassGrowthCounterTableInput

/-!
A one-bit intervention after an arbitrary instruction selects the
other exit or suppresses an increment. A halt still stutters, but
its immediate alarm can be suppressed. All later reads are taken
from a single ordinary trajectory of the changed row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
open Ruler (frame add)

variable {k : Nat} (p : Program k) (c : State k)

/-- Exactly the cases where the two selected configurations differ.
A saturating decrement on zero with identical exits is degenerate. -/
def distinct : Prop :=
  match p c.pc with
  | .incX _ | .incY _ => True
  | .decX q r => q≠r ∨ c.x≠0
  | .decY q r => q≠r ∨ c.y≠0
  | .halt => False

theorem distinction : update p c false≠update p c true ↔ distinct p c := by
  cases a : p c.pc <;> simp [update,distinct,a]
  · by_cases h : c.x=0 <;> simp [h] <;> omega
  by_cases h : c.y=0 <;> simp [h] <;> omega

theorem contrast : update p c (!expected p c)≠Two.step p c ↔ distinct p c := by
  rw [←actual,←distinction]
  cases expected p c
  · exact ne_comm
  rfl

variable {p c} {u : Window}

theorem Holds.persist (h : Holds p c u) (b : Bool) (n : Nat) :
    let v := setBit p u b
    let r := resume p v
    let a := state p r n
    let t := travel p v+elapsed p r n
    n<t ∧ a.data=frame v.data t ∧
      read p a=source p (update p c b) n ∧
      (alarm p (post a)=true ↔ Two.stopped p (source p (update p c b) n)) ∧
      0<cost p a ∧ elapsed p r n+cost p a=elapsed p r (n+1) := by
  obtain ⟨_,_,_,_,_,l,g⟩ := h.select b
  obtain ⟨d,e,j⟩ := g.trajectory n
  refine ⟨by omega,?_,d.readout,d.step.2.2.1,g.schedule n⟩
  rw [e,add]
  rfl

theorem Holds.flip (h : Holds p c u) :
    let v := post u
    let w := setBit p u (!signal p u)
    let j := port p v
    w.width=v.width ∧ port p w=j ∧
      w.data j=(!v.data j) ∧ (∀ i, i≠j → w.data i=v.data i) ∧
      report p v=c ∧ report p w=c ∧
      relay p v=Two.step p c ∧ relay p w=update p c (!expected p c) ∧
      (relay p w≠relay p v ↔ distinct p c) ∧
      (alarm p w=true ↔ Two.stopped p c ∧ (!expected p c)=true) := by
  have a := h.recovered (signal p u)
  rw [unchanged] at a
  obtain ⟨f,e,_⟩ := a
  obtain ⟨g,t,_⟩ := h.recovered (!signal p u)
  obtain ⟨_,r,_,l,s,_⟩ := h.select (!signal p u)
  obtain ⟨q,_,_,d,_⟩ := h.step
  rw [h.written] at s l
  dsimp only
  refine ⟨g.trans f.symm,t.trans e.symm,?_,?_,q,r,d,?_,?_,?_⟩
  · rw [e]
    simp [setBit,replace,signal,post]
  · intro i j
    rw [e] at j
    simp [setBit,replace,j]
  · rw [h.written];exact s
  · rw [d,h.written,s]
    exact contrast p c
  rw [h.written];exact l

theorem switch (p : Program k) (c : State k) (n : Nat) :
    let u := state p (initial p c) n
    let d := source p c n
    let v := post u
    let w := setBit p u (!signal p u)
    let j := port p v
    v.data=frame ((code p).row (input c)) (elapsed p (initial p c) n+1) ∧
      w.data j=(!v.data j) ∧ (∀ i, i≠j → w.data i=v.data i) ∧
      report p v=d ∧ report p w=d ∧
      (relay p w≠relay p v ↔ distinct p d) ∧
      (∀ b m, let z := setBit p u b
              let r := resume p z
              let a := state p r m
              let t := travel p z+elapsed p r m
              m<t ∧ a.data=frame z.data t ∧
                read p a=source p (update p d b) m ∧
                (alarm p (post a)=true ↔ Two.stopped p (source p (update p d b) m))) := by
  have h := ((installed p c).trajectory n).1
  obtain ⟨_,_,e,f,q,r,_,_,d,_⟩ := h.flip
  refine ⟨(loop p c n).1,e,f,q,r,d,?_⟩
  intro b m
  obtain ⟨a,g,v,j,_⟩ := h.persist b m
  exact ⟨a,g,v,j⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
