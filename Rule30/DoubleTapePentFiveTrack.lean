import Rule30.DoubleTapePentPulsePackets

/-! Every one of the five outgoing labels has a moving right edge.
At site −500 the last low of this transition is 101 ticks later
for each step down in the label. All later candidate slots are high. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.FiveRead
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Receiver.Wave.Dispatch
variable {q : State} {x y : Row} {p : Int} {z : Nat}

private theorem marker (a : Lane .right x z p) : Fits x (p-7) 12 2260 := by
  have align : (95+p+11*z)%101=90 := a.1
  intro i hi
  by_cases l : i<7
  · rw [a.early _ (by omega),stock,bit.same (j:=83+i) (by omega)]
    exact (show ∀ k : Fin 7,bit (83+k.val)=(2260:Nat).testBit k.val by
      decide +kernel) ⟨i,l⟩
  rw [show p-7+↑i=p+↑(i-7:Nat) by omega,a.2.1.1 _ (by change _<5;omega)]
  exact (show ∀ k : Fin 12,7≤k.val →
    (17:Nat).testBit (k.val-7)=(2260:Nat).testBit k.val by decide +kernel) ⟨i,hi⟩ (by dsimp;omega)

theorem low (a : Lane .right x z p) : frame x 5 (p-3)=false := by
  have g := Quick.reveal (marker a) 5 4 (by decide)
  rw [show p-7+↑(4:Nat)=p-3 by omega] at g
  exact g.trans (by decide +kernel)

def blocks (q : State) : Nat := [32,27,22,11,0][q.val]!
def slot (q : State) := 1601-101*q.val
def plain (t : Nat) := stock (t-1118) (-36-↑(t-1118:Nat))

theorem geometry (q : State) :
    wait q+10*blocks q+5=slot q-1118 ∧
    (-810:Int)+↑(place q)-9*↑(blocks q)+↑(wait q+10*blocks q:Nat)= -38 ∧
    1197≤slot q ∧ slot q≤1601 ∧ plain (slot q)=true := by decide +revert +kernel

theorem strike (a : Impact 464 x y q) :
    frame x (slot q-1118) (-36-↑(slot q-1118:Nat))=false := by
  obtain ⟨e,d,l,u,_⟩ := geometry q
  have h := low (a.lane.right (blocks q)).1
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc,e] at h
  rw [Quad.high 464 x _ _ (by unfold Quad.cells;omega),
    show -36-↑(slot q-1118:Nat)= -810+↑(place q)-9*↑(blocks q)-3 by omega]
  exact h

theorem calm (a : Impact 464 x y q) {t : Nat} (l : slot q+25≤t) (u : t≤6068) :
    frame x (t-1118) (-36-↑(t-1118:Nat))=plain t := by
  obtain ⟨e,d,b,_,_⟩ := geometry q
  let k := blocks q+3
  let n := wait q+10*k
  have z : n≤t-1118 := by unfold n k;omega
  have c := Beat.stays (t:=t-1118-n) (j:=-36-↑(t-1118:Nat))
    (a.lane.right k).1 (by unfold n k;omega)
  have a₁ : wait q+10*k+(t-1118-n)=t-1118 := Nat.add_sub_of_le z
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc,a₁] at c
  rw [Quad.high 464 x _ _ (by unfold Quad.cells;omega)]
  exact c

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.FiveRead
