import Rule30.DoubleTapeThreeSync

/-! The last key is 1. Its western ray is pure period-101 stock.
The returning marker keeps moving east. Seven sites at a fixed
position then exclude the delimiter forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Finish
open Ruler
set_option Elab.async false

variable {x y : Row} {s : Script} {q z : State} {k : Key} {i t n : Nat}

def last : Row := fun j => card 1 (j-2)

theorem card_one (h : Down x last) : Drive x 1 ∧ shield x=x := by
  have e (j : Int) (lo : j< -2) : x j=card 1 j := by
    have v := h (j+2) (by omega)
    rwa [shift,last,show j+2+ -2=j by omega,show j+2-2=j by omega] at v
  refine ⟨fun i _ hi => e i hi,?_⟩
  funext j
  unfold shield
  split
  · rw [e _ (by omega),card,if_pos (by omega)]
  rfl

private theorem exclude (p : Fin 101) :
    ¬∀ i : Fin 7, bit (61+i.val+10*p.val)=card 0 (-34+i.val) := by
  decide +revert +kernel

theorem away (e : Down x last) (m : Mode x q) (later : 303<t) (j : Int) (hi : j≤ -28) :
    run x t j=stock t (j-t) := by
  obtain ⟨d,eq⟩ := card_one e
  have h := (d.first m).1
  rw [eq] at h
  have le := (params 1 q).1
  have bound (r : State) :
      3606≤10*start 1 r+9*lag 1 r := by decide +revert +kernel
  have b := bound q
  let k := (t-lag 1 q)/10+1
  have a := (h.right k).2 (t-lag 1 q) (by unfold k;omega) (j-t)
    (by unfold k;omega)
  rw [←Ruler.add,show lag 1 q+(t-lag 1 q)=t by omega,frame,Int.sub_add_cancel] at a
  exact a

theorem silent (e : Down x last) (m : Mode x q) (t : Nat) : ¬Drive (run x t) 0 := by
  intro r
  obtain ⟨d,_⟩ := card_one e
  by_cases lt : t≤303
  · have a := (d.during m lt).gap lt r
    by_cases u : t=0
    · subst t
      exact (by decide : (1:Key)≠0) (d.control.symm.trans r.control)
    let b : Fin 3 := ⟨t/101-1,by omega⟩
    have eq : 101*(b.val+1)=t := by dsimp [b];omega
    exact d.offset (r:=0) m b (by rwa [eq])
  apply exclude ⟨t%101,by omega⟩
  intro i
  have v := away e m (by omega : 303<t) (-34+i.val) (by omega)
  rw [r _ (by omega) (by omega),stock] at v
  exact (bit.same (by dsimp only;omega)).trans v.symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Finish
