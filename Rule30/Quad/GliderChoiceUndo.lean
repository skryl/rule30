import Rule30.Quad.GliderChoiceProbe
import Rule30.Quad.GliderChoiceChanged0
import Rule30.Quad.GliderChoiceChanged1
import Rule30.Quad.GliderTallyControl

/-! Causality check. Reinstate only the selected cell at the write
sample. The immediate response vanishes and the later written bit
changes, reversing both the delay choice and the next address.
The ordinary run does not use this intervention. -/
namespace Rule30.Quad.Glider.Choice
open Ruler Packet
open Table (Reach Stable Port)

theorem undoPath (p : Bool) : Reach (erase p) (Table.goal p) := by
  cases p
  · have z : Reach Table.lookupZero (Table.goal false) := fun {_} {_} =>
      Table.lookupZeroPass.seq Table.endZeroPass (by decide) (by decide)
    exact fun {_} {_} => changed0Pass.seq z (by decide) (by decide)
  have z : Reach Table.lookupOne (Table.goal true) := fun {_} {_} =>
    Table.lookupOnePass.seq Table.endOnePass (by decide) (by decide)
  exact fun {_} {_} => changed1Pass.seq z (by decide) (by decide)

theorem earlyPath (p : Bool) : Reach (trigger p) (Table.goal (!p)) := by
  cases p
  · have z : Reach Table.lookupOne (Table.goal true) := fun {_} {_} =>
      Table.lookupOnePass.seq Table.endOnePass (by decide) (by decide)
    exact fun {_} {_} => forced0Pass.seq z (by decide) (by decide)
  have z : Reach Table.lookupZero (Table.goal false) := fun {_} {_} =>
    Table.lookupZeroPass.seq Table.endZeroPass (by decide) (by decide)
  exact fun {_} {_} => forced1Pass.seq z (by decide) (by decide)

def undo (x : Row) (j : Int) (p : Bool) := Tally.flip (frame x 34) (address j p)

variable {x : Row} {j : Int} {p : Bool} {s : Stream}

theorem Read.undoStep (h : Read x j p true false s) :
    let y := undo x j p
    y (address j p)=x (address j p) ∧ frame y 1 (address j p-1)=false ∧
    Send (frame y 2080) (j-2753) p s := by
  have a : Has (undo x j p) (j-2753) (length p) (erase p).raw :=
    Tally.flipped h.crossing (pos p)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [undo,Tally.flip,Courier.set,if_pos rfl,h.probe.selected.1,h.probe.selected.2.1]
    cases p <;> decide
  · rw [show address j p-1=j-2753+↑(pos p-1) by unfold address;cases p <;> simp [pos] <;> omega]
    exact (after a 1 (m:=2725) (by cases p <;> decide) (pos p-1)
      (by cases p <;> decide)).symm.trans (by cases p <;> decide +kernel)
  have f : Stable (undo x j p) (j-2753) 34 2080 ∧ Port (frame (undo x j p) 2080) (j-2753) p :=
    undoPath p a
  have g : Stable (frame x 34) (j-2753) 34 2080 := by
    have b : Table.Port x (j-2753+2753) p := by rw [Int.sub_add_cancel];exact h.port
    have z := (Table.cross h.bits b).1
    intro i hi
    rw [←add]
    simpa only [Nat.zero_add] using z (34+i) (by omega)
  have e := f.1.equal g (by
    intro i hi
    rw [undo,Tally.flip,Courier.set,if_neg (by unfold address;omega)])
  rw [←add,show 34+2080=2114 by decide] at e
  exact ⟨f.2,h.stage.2.unit.keep (e.mono (by rw [Kind.width];omega)),
    h.stage.2.tape.keep (e.mono (by omega))⟩

theorem Read.chooseTime (h : Read x j p true false s) :
    let y := undo x j p
    Probe x j p true ∧ y (address j p)=x (address j p) ∧
    frame y 1 (address j p-1)=false ∧
    frame x 2114 (j-2748)=(!p) ∧ frame y 2080 (j-2748)=p ∧
    Machine (frame x (4974+46*(!p).toNat)) (j-6513) p s ∧
    Machine (frame y (4940+46*p.toNat)) (j-6513) (!p) s := by
  obtain ⟨a,b,c⟩ := h.undoStep
  have f := c.step.2
  rw [←add,show j-2753-3760=j-6513 by omega,show 2080+time p=4940+46*p.toNat by unfold time;omega] at f
  have u := c.port.bit
  rw [show j-2753+5=j-2748 by omega] at u
  have g := h.advance.2
  have w := h.write.2.2.2.2
  rw [show Table.pick true false p=(!p) by cases p <;> decide] at g w
  rw [Bool.not_not] at g
  exact ⟨h.probe,a,b,w,u,g,f⟩

end Rule30.Quad.Glider.Choice
