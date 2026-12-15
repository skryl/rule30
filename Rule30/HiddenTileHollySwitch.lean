import Rule30.HiddenTileHollySeam

/-! On the six-rule program the second input pin can select
a persistent live orbit or a generated halt after three turns.
Both detectors and the entire clock use the same locations. -/
namespace Rule30.HiddenTile.Holly.Home.Direct

open Queue (tape)
open Queue.Six (program fitsAll empty stop ended)
open Ivy.Fifo (line)

abbrev demo := Queue.Six.program
def live := [true,true,true]
def halt := [true,false,true]

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

theorem closed : Closed (feed demo (demo.size-1)) := by
  refine ⟨(operations (control (feed demo (demo.size-1)))).take 512,?_⟩
  decide +kernel

theorem running (i : Value) (z : stop i=none) : ∀k,line demo (tape i) k≠[] := by
  intro k
  simp [demo,empty,ended,z]

theorem experiment :
    ∃e : Encoding,Pins e ∧ ∀i : Value,
      Loaded (e.row (tape i)) demo (tape i) ∧
      (∀t,detector.fires (run (e.row (tape i)) t) ↔ ∃k,t=date k ∧ ended i k=true) ∧
      (stop i=none → ∀t,run (e.row (tape i)) (t+417222) sensor=run (e.row (tape i)) t sensor) := by
  obtain ⟨e,a,h⟩ := installation (cyclic demo)
  have z (w : List Bool) : Loaded (e.row w) demo w := h w
  refine ⟨e,a,fun i => ⟨h _,fun t => ?_,fun b => ?_⟩⟩
  · rw [(z _).spatial (fitsAll i)]
    apply exists_congr
    intro k
    rw [demo,empty]
  exact (z _).live (fitsAll i) closed (running i b)

theorem switch :
    ∃x y : Row,
      (∀j,x j≠y j ↔ j=73) ∧ x 73=false ∧ y 73=true ∧
      Loaded x demo halt ∧ Loaded y demo live ∧
      (∀t,run y (t+417222) sensor=run y t sensor) ∧
      (∀t,run x t sensor≠run y t sensor ↔ ∃k,3≤k ∧ t=69537*k+1447) ∧
      (∀t,detector.fires (run x t) ↔ ∃k,3≤k ∧ t=69537*k+1121) ∧
      ¬detector.eventually y := by
  obtain ⟨e,a,h⟩ := experiment
  have hx : Loaded (e.row halt) demo halt := (h 1).1
  have hy : Loaded (e.row live) demo live := (h 3).1
  refine ⟨e.row halt,e.row live,?_,(Ready.read hx).2.1,(Ready.read hy).2.1,hx,hy,
    (h 3).2.2 rfl,?_,?_,?_⟩
  · intro j
    rw [a]
    simp [halt,live]
  · intro t
    rw [hx.difference (fitsAll 1) hy (fitsAll 3) (running 3 rfl)]
    apply exists_congr
    intro k
    change (t=156+mark k ∧ line demo (tape 1) k=[]) ↔ _
    rw [demo,empty,ended,show stop 1=some 3 by rfl]
    simp only [decide_eq_true_eq]
    unfold mark period
    omega
  · intro t
    rw [show halt=tape 1 by rfl,(h 1).2.1 t]
    apply exists_congr
    intro k
    rw [ended,show stop 1=some 3 by rfl]
    simp only [decide_eq_true_eq]
    unfold date anchor period
    omega
  rintro ⟨t,r⟩
  obtain ⟨k,_,z⟩ := (hy.spatial (fitsAll 3) t).mp r
  exact running 3 rfl k z

end Rule30.HiddenTile.Holly.Home.Direct
