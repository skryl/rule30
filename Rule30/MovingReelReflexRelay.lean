import Rule30.MovingReelReflex

/-!
The second gate uses the actual selected bit in the preceding row.
Clearing that one site at the handoff is a separate diagnostic.
-/
namespace Rule30.MovingReel.Reflex
open Reed (Slot result)

structure Port (z : Row) (u : Bool) : Prop where
  left : z 5=true
  right : z 7=true
  outer : z 6=true → z 8=true
  next : step z 5=u
  back : step (step z) 5=true

variable {p : Slot} {u : Bool} {z x y : Row}

theorem loaded.port (a : loaded p u z y) : Port (run z 41) u :=
  ⟨a.pins.2.2.2.1,a.entry.2.1,by rw [a.entry.1];exact a.entry.2.2,
    a.pins.2.2.1,a.pins.2.2.2.2⟩

theorem Port.first (e : Port z u) :
    step z 6=false ∧ step z 7=(!z 6) ∧ (z 6=true → step z 8=false) := by
  change localRule (z 5) (z 6) (z 7)=_ ∧ localRule (z 6) (z 7) (z 8)=_ ∧
    (_ → localRule (z 7) (z 8) (z 9)=_)
  rw [e.left,e.right]
  refine ⟨?_,?_,?_⟩
  · simp [localRule]
  · simp [localRule]
  intro h;simp [localRule,e.outer h]

theorem Port.second (e : Port z u) :
    step (step z) 6=(z 6 == u) ∧ step (step z) 7=(!z 6) := by
  change localRule (step z 5) (step z 6) (step z 7)=_ ∧
    localRule (step z 6) (step z 7) (step z 8)=_
  rw [e.next,e.first.1,e.first.2.1]
  cases h : z 6
  · cases u <;> exact ⟨rfl,rfl⟩
  rw [e.first.2.2 h]
  cases u <;> exact ⟨rfl,rfl⟩

theorem Port.final (e : Port z u) : run z 3 6=(z 6 && !u) := by
  change localRule (step (step z) 5) (step (step z) 6) (step (step z) 7)=_
  rw [e.back,e.second.1,e.second.2]
  cases z 6 <;> cases u <;> rfl

def erase (z : Row) : Row := fun j=>if j=6 then false else z j

theorem Port.erased (e : Port z u) : Port (erase z) u := by
  refine ⟨e.left,e.right,by simp [erase],?_,?_⟩
  · change localRule (z 4) (z 5) false=_
    rw [←e.next]
    change _=localRule (z 4) (z 5) (z 6)
    rw [e.left];rfl
  have l : step (erase z) 5=step z 5 := by
    change localRule (z 4) (z 5) false=localRule (z 4) (z 5) (z 6)
    rw [e.left];rfl
  have h : step (erase z) 6=step z 6 := by
    change localRule (z 5) false (z 7)=localRule (z 5) (z 6) (z 7)
    rw [e.right];simp [localRule]
  change localRule (step z 4) (step (erase z) 5) (step (erase z) 6)=_
  rw [l,h];exact e.back

set_option maxRecDepth 5000

theorem loaded.cascade (a : loaded p u z y) :
    run z 41 6=result p ∧ run z 42 7=(!run z 41 6) ∧
    run z 43 6=(run z 41 6 == u) ∧ run z 44 6=(run z 41 6 && !u) := by
  rw [show 44=41+3 by decide,show 43=41+2 by decide,show 42=41+1 by decide,
    run_add,run_add,run_add]
  exact ⟨a.entry.1,a.port.first.2.1,a.port.second.1,a.port.final⟩

theorem loaded.diagnostic (a : loaded p false z y) (h : result p=true) :
    run z 41 6=true ∧ run z 44 6=true ∧ run (erase (run z 41)) 3 6=false := by
  rw [a.cascade.2.2.2,a.entry.1,h,a.port.erased.final]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.MovingReel.Reflex
