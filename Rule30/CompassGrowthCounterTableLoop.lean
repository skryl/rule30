import Rule30.CompassGrowthCounterTableStep

/-!
An arbitrary finite program at all selected instruction visits.
The sampling schedule depends on the table and on measured row
data. The equivalence below is for those visits only.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
open Ruler (frame add)

variable {k : Nat} (p : Program k)

def state (u : Window) := iterateSource (follow p) u

def elapsed (u : Window) : Nat → Nat
  | 0 => 0
  | n+1 => cost p u+elapsed (follow p u) n

def source (c : State k) := iterateSource (Two.step p) c

variable {p} {u : Window} {c : State k}

theorem Holds.trajectory (h : Holds p c u) (n : Nat) :
    let v := state p u n
    let t := elapsed p u n
    Holds p (source p c n) v ∧ v.data=frame u.data t ∧ n≤t := by
  induction n generalizing u c with
  | zero => exact ⟨h,(Ruler.origin _).symm,Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨l,a⟩ := h.advance
    obtain ⟨b,e,g⟩ := ih a
    refine ⟨b,?_,?_⟩
    · rw [elapsed,add,←physical];exact e
    rw [elapsed];omega

theorem Holds.schedule (h : Holds p c u) (n : Nat) :
    0<cost p (state p u n) ∧
      elapsed p u n+cost p (state p u n)=elapsed p u (n+1) := by
  refine ⟨(h.trajectory n).1.advance.1,?_⟩
  induction n generalizing u c with
  | zero => simp [elapsed,state,iterateSource]
  | succ n ih =>
    have e := ih h.advance.2
    change elapsed p u (n+1)+cost p (state p (follow p u) n)=elapsed p u (n+1+1)
    rw [elapsed,Nat.add_assoc,e]
    rfl

theorem Holds.observe (h : Holds p c u) (n : Nat) :
    let v := state p u n
    let z := post v
    let d := source p c n
    z.data=frame u.data (elapsed p u n+1) ∧
      read p v=d ∧ report p z=d ∧ bit p z=expected p d ∧
      (alarm p z=true ↔ Two.stopped p d) ∧
      relay p z=source p c (n+1) ∧
      0<cost p v ∧ elapsed p u n+cost p v=elapsed p u (n+1) := by
  obtain ⟨g,e,_⟩ := h.trajectory n
  obtain ⟨a,f,b,r,_⟩ := g.step
  refine ⟨?_,g.readout,a,f,b,?_,h.schedule n⟩
  · rw [add,←e];rfl
  rw [source,Stop.successor];exact r

theorem Holds.equivalent (h : Holds p c u) :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ n, alarm p (post (state p u n))=true := by
  constructor
  · rintro ⟨n,e⟩
    exact ⟨n,(h.observe n).2.2.2.2.1.mpr e⟩
  rintro ⟨n,e⟩
  exact ⟨n,(h.observe n).2.2.2.2.1.mp e⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
