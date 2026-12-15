import Rule30.CompassGrowthCounterWaveSim

/-!
The test at the end of the actual Y transfer is necessary
for the positive detector event. Two complementary interventions
erase its two-cell marker or reverse its one-cell completed write.
Neither intervention is part of the encoding or the simulation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop.Wave
open Ruler (frame)

variable (x y : Nat)

theorem decision :
    let q := layout (x+y)
    let s := onRay x y (2*y)
    let z := sense q s
    read q z=⟨.test false (odd y),x+y,0⟩ ∧
      read q z=config x y (2*y) ∧ exit q z=odd y := by
  let q := layout (x+y)
  have f : q.finish 0=q.start 0+2*(x+y) := q.size 0
  have v := loop x y (2*y)
  dsimp only at v
  obtain ⟨p,e⟩ := early x y (2*y) (Nat.le_refl _)
  change visit x y (2*y)=.move 0 false (q.start 0+2*x+2*y) at p
  rw [show q.start 0+2*x+2*y=q.finish 0 by omega] at p
  rw [e,p,encoded] at v
  let z := sense q (onRay x y (2*y))
  have l := v.1.live
  dsimp only at l
  rw [←p,e,p] at l
  have a : read q z=report q y (last q) := l.1
  have b : exit q z=true ↔ next q y (last q)=.stop := l.2.2.1
  have m : odd (q.finish 0-q.start 0)=false := decide_eq_false (by omega)
  refine ⟨?_,(v.2.2 True.intro).1,?_⟩
  · change read q z=_
    rw [a,last,report]
    simp [state,m,show odd 0=false by rfl,show (q.finish 0-q.start 0)/2=x+y by omega]
  change exit q z=_
  cases c : odd y <;> simp [next,last,c] at b <;> exact b

theorem erase :
    let q := layout (x+y)
    let z := onRay x y (2*y)
    let v := erased x y
    let r := q.ray 0
    z (r+2)=true ∧ v (r+2)=false ∧
      frame z 1 r=true ∧ frame v 1 r=false ∧
      exit q (sense q v)=false ∧ frame v (lag q) (q.aux 0)=odd y := by
  let q := layout (x+y)
  let z := onRay x y (2*y)
  let v := erased x y
  let r := q.ray 0
  obtain ⟨g,w,_,d,_⟩ := written x y
  have a : tip q=r+1 ∨ tip q=r+2 := (q.d.tape.deeper 0).positions
  have b : z (r+2)=true := g.2.2.1.trans (decide_eq_true rfl)
  have c : v (r+2)=false := by
    change Pulse.Socket.replace z (tip q) false (r+2)=_
    rw [Pulse.Socket.replace,if_pos (by omega)]
  have u : v (r+1)=false := by
    change Pulse.Socket.replace z (tip q) false (r+1)=_
    rw [Pulse.Socket.replace]
    split
    · rfl
    exact g.1.gap (r+1) (by change r<r+1;omega) (by change r+1<tip q;omega)
  have h : v r=false := by
    change Pulse.Socket.replace z (tip q) false r=_
    rw [Pulse.Socket.replace,if_neg (by omega)]
    exact g.2.1
  refine ⟨b,c,g.2.2.2.trans (by change (false ^^ z (r+2))=true;rw [b];rfl),?_,?_,?_⟩
  · change frame v (0+1) r=_
    rw [Pulse.update]
    simp [frame,run,h,c,u]
  · have o : q.aux 0<r := q.d.tape.decreasing (Nat.lt_succ_self _)
    change exit q (sense q v)=_
    rw [exit,sense,replace,if_neg (by change r≠q.aux 0;omega),
      replace,if_pos rfl,replace,if_neg (by change r+2≠q.aux 0;omega),c]
    simp
  have e := w.diagnostic
  rw [(delivered _ y).1,d,Bool.not_not] at e
  exact e

/-- A one-site intervention after the transfer, at the receiver. -/
def reversed := replace (run (seed x y) (delay x y)) (target x y) (odd y)

theorem one_site :
    let u := run (seed x y) (delay x y)
    let v := reversed x y
    let i := target x y
    v i=(!u i) ∧ (∀ j, j≠i → v j=u j) ∧
      (detector.eventually v ↔ ¬detector.eventually (seed x y)) := by
  have g : ∀ j, j≠target x y → reversed x y j=destination x y j := by
    intro j h
    rw [reversed,replace,if_neg h,(restored x y).1]
  have a : Queue.Flare.Socket (reversed x y) (station x y) :=
    below (armed x y) (fun i hi => g _ (Int.ne_of_lt hi))
  have e : reversed x y (target x y)=odd y := by simp [reversed,replace]
  dsimp only
  rw [(restored x y).1,e,received,Bool.not_not,detector_iff]
  refine ⟨rfl,g,?_⟩
  rw [←show odd y=false ↔ ¬y%2=1 by simp [odd],←e,target,←a.exact]
  exact ⟨fun ⟨t,h⟩ => ⟨t,(fires _).mp h⟩,fun ⟨t,h⟩ => ⟨t,(fires _).mpr h⟩⟩

/-- The marker intervention is made on the final live Y test,
after 2Y ordinary counter instructions, before the completed
write and strictly before the first stationary event. -/
theorem causal (b : odd y=true) :
    let q := layout (x+y)
    let t := 2*y
    let z := onRay x y t
    let v := erased x y
    config x y t=⟨.test false true,x+y,0⟩ ∧
      config x y (t+1)=⟨.stop,x+y,0⟩ ∧
      exit q (sense q z)=true ∧ exit q (sense q v)=false ∧
      frame z (lag q) (q.aux 0)=false ∧ frame v (lag q) (q.aux 0)=true ∧
      detector.fires (run (seed x y) (arrival x y)) ∧
      (∀ i<arrival x y, ¬detector.fires (run (seed x y) i)) ∧
      ¬detector.eventually (edited x y) := by
  obtain ⟨c,e,f⟩ := decision x y
  obtain ⟨_,_,_,_,a,h⟩ := erase x y
  obtain ⟨_,_,_,g,_⟩ := written x y
  rw [b] at c g
  exact ⟨e.symm.trans c,(first_halt x y b).1,f.trans b,a,g,h.trans b,
    (signal x y b).1,(signal x y b).2,suppressed x y b⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop.Wave
