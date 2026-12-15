import Rule30.CompassGrowthCounterTableFit

/-!
Every instruction reads one newly written Rule 30 bit. A decrement
tests at the address below the marker. An increment consumes a unit
written just below the marker itself. All outputs are interior sites.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
open Ruler (frame)

variable {k : Nat} {p : Program k} {c : State k} {u : Window} {i : Int}

theorem Fits.test (g : Fits p c u i) :
    frame u.data 1 (u.field k).ray=decide (amount p c=0) := by
  let r := (u.field k).ray
  have h : Pulse.Path u.data r i true := g.marker
  have b : i-r=2*↑(amount p c)+1 ∨ i-r=2*↑(amount p c)+2 := g.size
  have l : u.data r=false := g.clear
  change frame u.data (0+1) r=_
  rw [Pulse.update,Ruler.origin,l]
  by_cases a : amount p c=0
  · rcases b with e|e
    · rw [show r+1=i by omega,h.first,decide_eq_true a]
      simp
    rw [show r+2=i by omega,h.first,decide_eq_true a]
    simp
  rw [h.gap (r+1) (by omega) (by omega),h.gap (r+2) (by omega) (by omega),
    decide_eq_false a]
  rfl

theorem Fits.unit (g : Fits p c u i) : frame u.data 1 (i-1)=true := by
  have a := g.marker.order
  have e : u.data (i-1)=false := by
    by_cases h : i-1=(u.field k).ray
    · rw [h,g.clear]
    exact g.marker.gap _ (by omega) (by omega)
  change frame u.data (0+1) _=_
  rw [Pulse.update,Ruler.origin,e,show i-1+1=i by omega,g.marker.first]
  simp

theorem Fits.port (g : Fits p c u i) :
    output p u=if branch (p c.pc) then (u.field k).ray else i-1 := by
  change (if branch (p ((u.field k).pc k)) then (u.field k).ray else
    (u.field k).tip k u.width-1)=_
  rw [g.pc,g.tip]

theorem Holds.blank (h : Holds p c u) : u.data (output p u)=false := by
  obtain ⟨i,g⟩ := h
  have f := g.marker.order
  rw [g.port]
  split
  · exact g.clear
  by_cases e : i-1=(u.field k).ray
  · rw [e,g.clear]
  exact g.marker.gap _ (by omega) (by omega)

theorem Holds.inside (h : Holds p c u) : -(u.width:Int)<output p u ∧ output p u<0 := by
  obtain ⟨i,g⟩ := h
  have a := g.interior
  have b := g.marker.order
  have d := g.negative
  rw [g.port]
  split <;> omega

theorem Holds.written (h : Holds p c u) : signal p u=expected p c := by
  obtain ⟨i,g⟩ := h
  rw [signal,g.port,expected]
  split
  · exact g.test
  exact g.unit

theorem Holds.stopped (h : Holds p c u) : stop p u=true ↔ Two.stopped p c := by
  have e := h.written
  obtain ⟨i,g⟩ := h
  rw [stop,g.pc]
  cases a : p c.pc <;> simp [Two.stopped,e,expected,a,branch]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
