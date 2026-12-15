import Rule30.TwoReachRaceTallyTiming

/-!
The arithmetic bank ends with the actual carry on the cut and a
true guard directly above it. The elapsed register has the opposite
orientation, with its low digit nearest the cut. The prepared gap
between these signals is blank on every opening.
-/
namespace Rule30.Two.Reach.Race.Timed
open Feedback.Five.Arrival
open Rotor.Front.Pair.Compass
open DoubleTape
open Receiver.Socket
open Direction.Cascade (Train)
open Ruler (frame)

private theorem guard {x : Row} {j : Int} {ds : List (Fin 4)} (a : Train x j ds)
    (h : x (j+1)=true) : frame x (8*ds.length) (j-16*ds.length+1)=true := by
  induction ds generalizing j x with
  | nil => simpa [Ruler.origin] using h
  | cons d ds ih =>
    obtain ⟨s,t⟩ := a
    rw [List.length_cons,show 8*(ds.length+1)=8+8*ds.length by omega,Ruler.add,
      show j-16*↑(ds.length+1:Nat)+1=j-16-16*↑ds.length+1 by omega]
    exact ih t s.run.2.2

variable {x : Row} {n m : Nat} {d : Fin 4} {ds : List (Fin 4)}

private theorem release (h : Transfer.Installed x d ds)
    (t : Direction.Timer x n false true false) :
    frame x (5930+8*ds.length) (Transfer.floorRay ds.length+1)=true := by
  rw [Ruler.add]
  exact guard (h.train t) (Transfer.carry t (h.ready t)).2

theorem Bank.guard (a : Bank x d ds)
    (r : Record (Feedback.Five.Arrival.size (Transfer.scale ds.length*n)) x) (l : m≤n) :
    frame (frame (inlet x) (Transfer.period ds.length*m)) (5930+8*ds.length)
      (Transfer.floorRay ds.length+1)=true := by
  by_cases h : n=0
  · subst n
    rw [Nat.mul_zero] at r
    have f := release a.forced.2 (timer x)
    rw [show m=0 by omega,Nat.mul_zero,Ruler.origin,Ruler.add]
    rw [Ruler.add] at f
    refine Eq.trans ?_ f
    apply light_cone
    intro i low hi
    exact downstream (Equipped.tap a) r i (by unfold Transfer.floorRay at hi;omega)
  have p : 0<Transfer.scale ds.length*n := Nat.mul_pos (Transfer.scale.pos _) (by omega)
  have t : Direction.Timer (inlet x) (Transfer.scale ds.length*n) false true false := by
    generalize Transfer.scale ds.length*n=l at *
    cases l with
    | zero => omega
    | succ l => exact (Equipped.tap a).timer r
  have g := Transfer.Active.restore (x:=inlet x) (d:=d) (ds:=ds) ⟨t,a.installed⟩ l
  exact release g.2 g.1

namespace Setup
variable (b : Setup)

theorem resting :
    frame b.bank b.handoff b.start=false ∧ frame b.bank b.handoff (b.start+1)=true := by
  let n := b.width+1
  let y := clear b.bank (Transfer.marker n)
  have t : Direction.Timer y n false true false := Transfer.mark (Transfer.template.top _ _) _
  have a : Transfer.Installed y b.d b.ds := fun _ _ hi =>
    if_neg (by unfold Transfer.marker rightCell;omega)
  have e (j : Int) (l : b.start≤j) (u : j<201) :
      frame b.bank b.handoff j=frame y b.handoff j :=
    (a.trace t _ (by unfold handoff n;omega) j l u).symm
  have lt : b.start+1<201 := by unfold start Transfer.floorRay;omega
  rw [e _ (by omega) (by omega),e _ (by omega) lt]
  refine ⟨?_,release a t⟩
  have p := (a.train t).correct.2.1
  have c := (Transfer.carry t (a.ready t)).1
  rw [(Transfer.unit t).2.1,decide_eq_false (by unfold n;omega : n≠0)] at c
  rw [c,Bool.false_and,Bool.false_and,Direction.Cascade.last,←Ruler.add] at p
  exact p

theorem blank (i : Int) (lo : b.start-b.lead≤i) (hi : i<b.start) :
    frame b.origin b.handoff i=false := by
  rw [origin,Ruler.same (Tally.same _ _) _ _ lo]
  exact Direction.Cascade.aim.correct _ _ _ _ _ _ lo hi

theorem guard : frame b.origin b.handoff b.start=false ∧
    frame b.origin b.handoff (b.start+1)=true := by
  have h (j : Int) (hj : b.start≤j) : b.origin j=b.bank j :=
    (Tally.same _ _ _ (by omega : b.start-b.lead≤j)).trans (b.base j hj)
  rw [Ruler.same h _ _ (by omega),Ruler.same h _ _ (by omega)]
  exact b.resting

theorem nearest : b.start-b.lead<b.ray 0 := by
  let v := frame b.origin b.handoff
  let j := b.start+1-2*b.step
  have low : b.start-b.lead<j := by unfold j lead;omega
  have high : j<b.start := by have := b.positive;unfold j;omega
  have f : frame v b.step j=true := by
    let y : Row := fun i => if i<b.start+1 then false else v i
    have g : Tally.First y (b.start+1) :=
      ⟨(if_neg (by omega)).trans b.guard.2,fun _ h => if_pos h⟩
    have u (t : Nat) : Tally.First (frame y t) (b.start+1-2*t) := by
      induction t with
      | zero => simpa [Ruler.origin] using g
      | succ t ih =>
        rw [Ruler.add,show b.start+1-2*↑(t+1:Nat)=b.start+1-2*t-2 by omega]
        exact ih.next
    refine Eq.trans ?_ (u b.step).1
    apply light_cone
    intro i lo hi
    unfold y
    split
    · by_cases a : i=b.start
      · rw [a];exact b.guard.1
      exact b.blank i (by omega) (by omega)
    rfl
  have h := b.rays.shift 0 b.handoff
  rw [Nat.pow_zero,Nat.mul_one,Ruler.add] at h
  apply Classical.byContradiction
  intro bad
  have q := h.2 j (by omega)
  rw [b.blank _ (by omega) high] at q
  exact Bool.noConfusion (q.symm.trans f)

theorem active (i : Int) (hi : b.ray 0<i) (z : Nat) :
    frame (b.phase z) b.handoff i=frame b.origin b.handoff i := by
  induction z with
  | zero => simp [phase,Ruler.origin]
  | succ z ih =>
    have g := (b.rays.shift 0 (b.step*z+b.handoff)).2 i hi
    rw [Nat.pow_zero,Nat.mul_one,show b.step*z+b.handoff+b.step=b.step*(z+1)+b.handoff by
      rw [Nat.mul_succ];omega] at g
    rw [phase,←Ruler.add,g,Ruler.add]
    exact ih

theorem silent (i : Int) (hi : b.ray 0<i) (lo : i<b.start) (z : Nat) :
    frame (b.phase z) b.handoff i=false :=
  (b.active _ hi z).trans (b.blank _ (by have := b.nearest;omega) lo)

theorem digit (z : Nat) :
    frame (b.phase z) b.handoff (b.ray 0)=decide (z%2=1) := by
  induction z with
  | zero =>
    rw [phase,Nat.mul_zero,Ruler.origin,b.blank _ (Int.le_of_lt b.nearest) (b.limit 0).2]
    rfl
  | succ z ih =>
    have g := b.rays.flip 0 (b.step*z+b.handoff)
    rw [Nat.pow_zero,Nat.mul_one,show b.step*z+b.handoff+b.step=b.step*(z+1)+b.handoff by
      rw [Nat.mul_succ];omega] at g
    rw [phase,←Ruler.add,g,Ruler.add]
    change (!frame (b.phase z) b.handoff (b.ray 0))=_
    rw [ih,Bool.eq_iff_iff]
    simp
    omega

end Setup
end Rule30.Two.Reach.Race.Timed
