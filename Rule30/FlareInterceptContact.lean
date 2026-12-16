import Rule30.FlareInterceptSimulation

/-! At the turn every input letter has been consumed. The one
cell selected by the same rule used for all other heads controls
the direction of the port and the permanent fate of the clock. -/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

variable {m : Nat}

theorem written (h : 0<m) :
    (input m true).length=turn m ∧
    state m true (turn m)=other (pairs m) ∧ (pairs m).length>0 ∧
    First (fun i => sample (seed m true) i=true) (turn m) ∧
    read (seed m true) (turn m)=false ∧
    path (seed m true) (turn m+1)=path (seed m true) (turn m)-286 := by
  have r := incomingBit m (turn m) (by omega) (by unfold turn slot;omega)
  refine ⟨?_,generated m,by rw [size];omega,⟨r,?_⟩,?_,?_⟩
  · rw [input,List.length_append,size];rfl
  · intro j u
    change sample (seed m true) j ≠ true
    rw [ordinary m j true (fun _ => u)]
    decide
  · rw [read,r,decide_eq_true (by unfold turn;omega : turn m%2=1)];rfl
  rw [shift,r,move,if_pos rfl]

theorem diagnostic (m : Nat) :
    (∀ i,remove m i≠run (seed m true) (meet m) i ↔
      i=path (seed m true) (turn m)) ∧
    remove m (path (seed m true) (turn m))=false ∧
    ∀ t,¬double (test m) t := by
  rw [meetAt]
  refine ⟨only m,?_,veto m⟩
  have g := (here m (turn m) (by unfold turn slot;omega)).2
  rw [remove,Copy.flip,if_pos rfl,meet,g]
  rfl

theorem terminal (h : 0<m) :
    First (fun j => CTS.halted (state m true j)) (slot m) ∧
    path (seed m true) (slot m)=21 ∧
    First (double (trace (seed m true) 2)) (tickAt (slot m)+39) := by
  refine ⟨exactEmpty h,?_,alarmTime m⟩
  rw [back m _ (by unfold turn slot;omega) (by omega),Nat.sub_self]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
