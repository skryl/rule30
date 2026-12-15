import Rule30.CompassCaliperAlarm

/-!
Every successful read advances real Rule 30 time. Vertical
coordinates of a report and its comparison row are witnesses,
not clock settings of the reader.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Caliper
open Ruler (frame)
open Plan (Target)
open Pulse (Word)
open Queue (budget)
open ForwardSlice (Device)

variable {d m size : Nat} {u v y : View} {x z : State} {q : Device}
variable {l : Int} {f : Bool} {r : Row} {o : Option Bool}

theorem ticks (d : Nat) : 0<budget d 1 := by
  have k := Queue.minimum d (fun _ => false) 1
  rw [Queue.clockTicks] at k
  exact k

theorem Record.time (a : Record d u v m) :
    ∃ t>0, v.row=frame u.row t := by
  induction a with
  | stop g => exact ⟨_,ticks d,g.1⟩
  | next g _ ih =>
    obtain ⟨t,p,k⟩ := ih
    exact ⟨budget d 1+t,by omega,by rw [k,g.1,Ruler.add];rfl⟩

theorem Read.time (a : Read d u o v) : ∃ t>0, v.row=frame u.row t := by
  cases a with
  | one h => exact h.time
  | empty h k | zero h k =>
    obtain ⟨s,p,g⟩ := h.time
    obtain ⟨t,e,f⟩ := k.time
    exact ⟨s+t,by omega,by rw [f,g,Ruler.add]⟩

theorem Drift.time (a : Drift u v) : ∃ t, v.row=frame u.row t := by
  induction a with
  | stop => exact ⟨0,(Ruler.origin _).symm⟩
  | tick _ _ ih =>
    obtain ⟨n,g⟩ := ih
    exact ⟨1+n,by rw [Ruler.add];exact g⟩

theorem Append.time (a : Append u m v) : ∃ t, v.row=frame u.row t := by
  rw [Append] at a
  split at a
  · exact ⟨0,by rw [a,Ruler.origin]⟩
  obtain ⟨_,_,_,g,k⟩ := a
  rw [k.1];exact g.time

theorem Step.time (a : Step d q x f z) :
    ∃ t>0, z.view.row=frame x.view.row t := by
  obtain ⟨_,h,j,_⟩ := a
  obtain ⟨s,p,g⟩ := h.time
  obtain ⟨t,e⟩ := j.time
  exact ⟨s+t,by omega,by rw [e,g,Ruler.add]⟩

theorem Prefix.time (a : Prefix size d r l m x) :
    ∃ t>m, x.view.row=frame r t := by
  induction a with
  | begin h =>
    obtain ⟨_,_,_,g⟩ := h
    exact ⟨_,ticks d,g.1⟩
  | more _ g ih =>
    obtain ⟨s,p,h⟩ := ih
    obtain ⟨t,b,k⟩ := g.time
    exact ⟨s+t,by omega,by rw [k,h,Ruler.add]⟩

theorem Report.time (a : Report size d r l m) :
    ∃ t>m, ∃ s>t, ∃ x y v, Prefix size d r l m x ∧
      Step d (ForwardTandem.load size d r) x true y ∧ Record d y.view v 1 ∧
      y.view.row=frame r t ∧ v.row=frame r s := by
  obtain ⟨x,e,y,v,g,k⟩ := a
  obtain ⟨t,p,u⟩ := (Prefix.more e g).time
  obtain ⟨j,b,w⟩ := k.time
  exact ⟨t,by omega,t+j,by omega,x,y,v,e,g,k,u,by rw [w,u,Ruler.add]⟩

end Rule30.Rotor.Front.Pair.Compass.Caliper
