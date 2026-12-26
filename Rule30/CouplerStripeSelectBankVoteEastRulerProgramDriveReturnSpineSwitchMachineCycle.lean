import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchMachineRun
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchLong

/-! On every input to this board, the computed address
has period four, the V and W registers have period eight,
and each control pair appears every four returns. The same
claims hold with any finite list of additional rank literals. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Machine
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


theorem table (r : Machine) :
    r.next.next.address=(!r.address) ∧
    r.next.next.next.next=⟨r.g,r.z,r.u,!r.v,r.w ^^ (!r.g || r.z)⟩ := by
  rcases r with ⟨g,z,u,v,w⟩
  decide +revert +kernel

theorem options (r : Machine) (g z : Bool) :
    (r.g=g ∧ r.z=z) ∨ (r.next.g=g ∧ r.next.z=z) ∨
    (r.next.next.g=g ∧ r.next.next.z=z) ∨
    (r.next.next.next.g=g ∧ r.next.next.next.z=z) := by
  rcases r with ⟨a,b,c,d,e⟩
  simp only [next,address]
  decide +revert +kernel

variable {x : Row} {v : State} (h : Suffix x 0 (-35) (bits false false false true false v))
include h

theorem phase (m : Nat) :
    key x (m+2)=(!key x m) ∧ key x (m+4)=key x m := by
  have f (i : Nat) : key x (i+2)=(!key x i) := by
    rw [(forever h (i+2)).form,(forever h i).form,
      show i+2=i+1+1 by omega,(forever h (i+1)).stored,(forever h i).stored]
    exact (table _).1
  exact ⟨f m,by rw [show m+4=m+2+2 by omega,f,f,Bool.not_not]⟩

theorem four (m : Nat) :
    let r := state x m
    state x (m+4)=⟨r.g,r.z,r.u,!r.v,r.w ^^ (!r.g || r.z)⟩ := by
  rw [show m+4=m+1+1+1+1 by omega,(forever h (m+3)).stored,
    (forever h (m+2)).stored,(forever h (m+1)).stored,(forever h m).stored]
  exact (table _).2

theorem eight (m : Nat) : state x (m+8)=state x m := by
  rw [show m+8=m+4+4 by omega,four h,four h]
  simp

theorem each (m : Nat) (g z : Bool) :
    ∃k : Nat,m≤k ∧ k<m+4 ∧ (state x k).g=g ∧ (state x k).z=z := by
  have u := options (state x m) g z
  rw [←(forever h m).stored,←(forever h (m+1)).stored,←(forever h (m+2)).stored] at u
  rcases u with e|e|e|e
  · exact ⟨m,by omega,by omega,e⟩
  · exact ⟨m+1,by omega,by omega,e⟩
  · exact ⟨m+2,by omega,by omega,e⟩
  exact ⟨m+3,by omega,by omega,e⟩

omit h in
theorem program (g z u v w : Bool) (bs : List Bool) :
    let x := (loadedRow ⟨false,g,z,u,v,w⟩ bs).row
    state x 0=⟨g,z,u,v,w⟩ ∧
    ∀m,Visit x m (state x m) ∧ key x (m+2)=(!key x m) ∧
      (state x (m+4)).v=(!(state x m).v) ∧
      (state x (m+4)).w=((state x m).w ^^ (!(state x m).g || (state x m).z)) ∧ state x (m+8)=state x m := by
  let d : Input := ⟨false,g,z,u,v,w⟩
  let y := (loadedRow d bs).row
  have b : Suffix y 0 (-35) (bits false false false true false ⟨g,z⟩) := unchanged d bs
  refine ⟨?_,fun m => ⟨forever b m,(phase b m).1,?_,?_,eight b m⟩⟩
  · obtain ⟨_,a,c,f,o,r,_⟩ := pinsDown d bs
    dsimp only [state,Nat.mul_zero]
    rw [start,start,start,start,start,a,c,f,o,r]
  · rw [four b]
  rw [four b]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Machine
