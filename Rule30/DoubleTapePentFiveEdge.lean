import Rule30.DoubleTapePentFiveTrack

/-! At tick 6069 the next low-level disturbance has reached the probe.
Only the first bit off the shared stock is needed. Its discrepancy
propagates along one boundary for 35 steps. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.FiveRead
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Beat (wake Edge)
variable {x y z : Row} {q : State} {v : Loop}

theorem line (h : Edge x) (a : run x 1 0≠stock 1 (-8)) (n : Nat) (u : n<533) :
    frame x (n+1) (-1)≠stock (n+1) (-8) := by
  induction n with
  | zero =>
    rw [frame,show (-1:Int)+↑(0+1:Nat)=0 by decide];exact a
  | succ n ih =>
    rw [Ruler.add,tick,stock.next,show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,
      (h _ (by omega)).2,show (-8:Int)+1= -7 by decide,show (-8:Int)+2= -6 by decide]
    exact fun e => ih (by omega) (Bool.xor_left_inj.mp e)

theorem edge (a : Impact 464 x y q) (b : LeftEq y (v.make z)) :
    frame x (6069-1118) (-36-↑(6069-1118:Nat))≠plain 6069 := by
  have m : run (wake 464 x) 1 0≠stock 1 (-8) := by
    rw [Beat.late a b (by decide)]
    decide +kernel
  have g := line (Beat.wake_edge a) m 35 (by decide)
  rw [wake,move,shift,←Ruler.add] at g
  exact fun e => g (e.trans (show plain 6069=stock (35+1) (-8) by decide +kernel))

theorem repeats {t : Nat} (l : 1118≤t) : plain (t+101)=plain t := by
  rw [plain,plain,stock,stock]
  apply bit.same
  omega

theorem high {q : State} : plain (slot q+101)=true :=
  (repeats (by have a := geometry q;omega)).trans (geometry _).2.2.2.2

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.FiveRead
