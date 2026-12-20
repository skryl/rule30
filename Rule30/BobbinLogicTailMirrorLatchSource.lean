import Rule30.BobbinLogicTailMirrorLatchGate

/-! All snapshots and the exhaustion decision belong to the same
binary source trajectory. A separate theorem permits a diagnostic
change to the middle register values at an intermediate return. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def input (n : Nat) (o : Op) (a b : Bool) (f : Bool → State) :=
  Energy.literal 1 (board n o a b f)

def checkpoint (n i : Nat) (o : Op) (a b : Bool) (f : Bool → State) :=
  visible n i (front o) (lanes o a b f)

theorem observe (n i : Nat) (l : i≤n) (o : Op) (a b : Bool) (f : Bool → State) :
    let v := input n o a b f
    read v (stamp v (3*i))=⟨1,checkpoint n i o a b f⟩ := by
  dsimp only
  rw [Fifo.exact,input,Energy.install]
  exact snapshot _ _ l _ _

theorem reread (n : Nat) (o : Op) (a b : Bool) (f : Bool → State) :
    let v := input n o a b f
    read v (stamp v (3*n+28))=Cell.load (value n o a b) (dispatch f) ∧
    read v (stamp v (3*n+44))=f (value n o a b) := by
  dsimp only
  rw [Fifo.exact,Fifo.exact,input,Energy.install]
  exact ⟨stored ..,select ..⟩

/-- The same remaining controls compute the gate from either choice
of marker values at this return. -/
theorem override (n i : Nat) (l : i≤n) (o : Op) (a b : Bool) (f : Bool → State) :
    turns ⟨1,checkpoint n i o a b f⟩ (3*(n-i)+44)=f (value n o a b) := by
  have g : turns ⟨1,board n o a b f⟩ (3*i)=⟨1,checkpoint n i o a b f⟩ :=
    snapshot _ _ l _ _
  rw [←g,←turns.add,show 3*i+(3*(n-i)+44)=3*n+44 by omega,select]

theorem routed (n : Nat) (o : Op) (a b : Bool) (f : Bool → Word) :
    (∃t,line source (input n o a b (fun c => scan 0 (f c))) t=[]) ↔
      ∃t,line source (f (value n o a b)) t=[] := by
  rw [Fifo.halt,Fifo.halt,input,Energy.install,Depth.drop _ (3*n+44)]
  exact iff_of_eq (congrArg drains (select n o a b (fun c => scan 0 (f c))))

def stop (b : Bool) := State.mk 4 (if b then [] else [1])

theorem intrinsic (n : Nat) (o : Op) (a b : Bool) :
    (∃t,line source (input n o a b stop) t=[]) ↔ value n o a b=true := by
  rw [Fifo.halt,input,Energy.install,Depth.drop _ (3*n+44)]
  change drains (turns ⟨1,board n o a b stop⟩ (3*n+44)) ↔ _
  rw [select]
  cases value n o a b
  · exact iff_of_false (live (.inr rfl) (show Over (Safe 4) [1] by unfold Over;decide)
      (by decide)) (by decide)
  exact ⟨fun _ => rfl,fun _ => ⟨0,rfl⟩⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch
