import Rule30.DoubleTapeBoard

/-! A ten-tick moving cut just before the incoming marker arrives.
It supplies the extra column used to track independent data beside
the command. Arbitrary material after the marker is allowed. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler

set_option maxRecDepth 12000
set_option maxHeartbeats 14000000

dispatchCutCertificate lastTen 2260 838860 0 1 0 12 10 80 10 0 1 0 60 16

variable {y x : Row} {o : Int} {b : Nat}

private theorem final_trace (h : Lane .right y 2680 7) (t : Nat) (lt : t<10) :
    frame y t 0=stock (2680+t) 0 := by
  have e := Leg.entry (l:=.stayRight) h
  change Mark Form.right.group 14 9043 y (-2) at e
  have f : Mark lastTen_q0 12 lastTen_word y 0 := by
    refine ⟨?_,⟨0,by decide,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩⟩
    intro i hi
    have p := e.1 (2+i) (by omega)
    rw [show (-2:Int)+↑(2+i:Nat)=0+↑i by omega,←Nat.testBit_shiftRight] at p
    exact p
  have v := (lastTen _ _ f).2 t lt 0 (by decide)
  have proof (i : Fin 10) :
      (lastTen_drive >>> (2*i.val)).testBit 0=stock (2680+i.val) 0 := by
    decide +revert +kernel
  exact v.trans (proof ⟨t,lt⟩)

private theorem leading (h : Lane .right y 820 (1681+1818*b))
    (t : Nat) (lt : t<1870) (j : Int) (hj : j≤0) :
    frame y t j=stock (820+t) j := by
  by_cases low : j<0 ∨ 0<b
  · exact (h.right 187).2 t lt j (by omega)
  by_cases early : t<1860
  · exact (h.right 186).2 t early j (by omega)
  have r := (h.right 186).1
  rw [show 1681+1818*(b:Int)-9*↑(186:Nat)=7 by omega] at r
  have v := final_trace r (t-1860) (by omega)
  rwa [←add,show 1860+(t-1860)=t by omega,show 2680+(t-1860)=820+t by omega,
    show (0:Int)=j by omega] at v

/-- The command and its upper neighbor are fixed until the gate,
and through an entire period when the marker has not yet arrived. -/
theorem Incoming.driver (h : Incoming x o b)
    (t : Nat) (lt : t<1870 ∨ (0<b ∧ t<2020)) :
    frame (shift x o) t (-1)=(!stock (820+t) (-1)) ∧
    frame (shift x o) t 0=stock (820+t) 0 := by
  obtain ⟨z,edge,head⟩ := h
  have v (j : Int) (hj : j≤0) : frame z t j=stock (820+t) j := by
    rcases lt with e|⟨pos,e⟩
    · exact leading head _ e _ hj
    exact (head.right 202).2 t e _ (by omega)
  have q := Ruler.front edge t
  have l := q.1
  rw [v _ (by decide)] at l
  refine ⟨?_,(q.2 0 (by decide)).trans (v _ (by decide))⟩
  cases e : stock (820+t) (-1) <;> rw [e] at l <;> simpa using l

end Rule30.Rotor.Front.Pair.Compass.DoubleTape
