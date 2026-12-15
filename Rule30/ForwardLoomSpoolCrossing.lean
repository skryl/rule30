import Rule30.ForwardLoomSpoolVeto

/-! Account for all raw input and all new V tokens consumed by
the current run before a negative aperture. -/
namespace Rule30.ForwardLoom.Spool
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (live)
open Spark.Source (program)

variable {n b c z k : Nat} {s w : Word}

theorem Past.earlierStamp (p : Past n w) (a : live program w k) :
    offset n w+stamp n w k=Fold.stamp n (older n w) (steps n w+k) := by
  rw [offset,stamp,←Nat.mul_add,p.bridge a];rfl

theorem Past.earlierDate (p : Past n w) :
    offset n w+ticks n w=Fold.ticks n (older n w) := by
  rw [offset,ticks,←Nat.mul_add,p.equalTime];rfl

theorem crossing (h : Valid n b z s) (a : 3*c<b) :
    let v := input n b c z s
    ∃d,size n+2*weight s≤d ∧ d<index n z ∧ stamp n v d<ticks n v ∧
      ticks n v<stamp n v (d+1) := by
  let v := input n b c z s
  have l := h.bound (Or.inr a)
  have p : Past n v := h.past l
  have f : steps n v=4*z := by unfold v;rw [steps,h.density l]
  obtain ⟨r,u,j,t,g⟩ := Fold.crossing n h.previous a
  have e : older n v=Fold.input n b c (flags (lead n z++s)) := h.expand l
  rw [←e,←p.earlierDate] at t g
  have := h.le;have := h.low
  unfold Fold.size Fold.active at u
  let d := r-steps n v
  have i : steps n v+d=r := by unfold d;omega
  have q (k : Nat) : offset n v+stamp n v k=Fold.stamp n (older n v) (steps n v+k) :=
    p.earlierStamp (fun y _ => permanent h a y)
  have m := q d
  have w := q (d+1)
  rw [i] at m
  rw [←Nat.add_assoc,i] at w
  refine ⟨d,?_,?_,?_,?_⟩
  · rw [size,h.ones];omega
  · unfold index;omega
  · change stamp n v d<ticks n v;omega
  change ticks n v<stamp n v (d+1);omega

end Rule30.ForwardLoom.Spool
