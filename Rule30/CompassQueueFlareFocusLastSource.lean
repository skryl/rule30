import Rule30.CompassQueueFlareFocusFull

/-! Two tapes share a full prefix including the same unbounded
number of nonempty writes. The final initial symbol is promoted
on either branch. One branch goes on writing forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Last
open Nor (program target written Active Writes)
open CTS (Config next halted)

def stem (m : Nat) := Nor.tape m true
def input (m : Nat) (b : Bool) := stem m++[b]
def state (m : Nat) (b : Bool) (u : Nat) := Nor.atStep (input m b) u
def launchState (m : Nat) (b : Bool) : Config program :=
  ⟨target.mark,b::true::written (m+1)⟩

theorem length (m : Nat) : (stem m).length=Nor.depth m+1 := Nor.length ..

theorem appends (m : Nat) : batch program 0 (stem m)=true::written (m+1) := by
  have e := complete program (stem m) []
  rw [List.append_nil] at e
  have g := Full.ending m true
  change iterateSource next (CTS.initial program (stem m)) (stem m).length=_ at g
  rw [e] at g
  exact congrArg CTS.Config.tape g

theorem promoted (m : Nat) (b : Bool) : state m b (stem m).length=launchState m b := by
  rw [state,Nor.atStep,Nor.start,input,complete,appends,cfg,launchState]
  rw [show Queue.phase program (address (stem m))=target.mark from Full.qualified ..]
  rfl

theorem activeBefore (m : Nat) (b : Bool) (i : Nat) (h : i<(stem m).length) :
    Active (state m b i) ∧
    (Writes (state m b i) ↔ Writes (Nor.atStep (stem m) i)) := by
  have e := (Nor.generated m).1 i (by rw [length] at h;omega)
  change Active (Nor.atStep (stem m) i) at e
  obtain ⟨u,y,w,l,rfl⟩ : ∃ u y w,stem m=u++(y::w) ∧ i=u.length := by
    have f := List.take_append_drop i (stem m)
    cases z : (stem m).drop i with
    | nil =>
      have g := List.length_drop (i:=i) (l:=stem m)
      rw [z,List.length_nil] at g;omega
    | cons y w =>
      rw [z] at f
      exact ⟨_,_,_,f.symm,by rw [List.length_take,Nat.min_eq_left (by omega)]⟩
  rw [state,input]
  unfold Nor.atStep Nor.start at e ⊢
  rw [l,complete] at e
  rw [l,List.append_assoc,complete,complete]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro g
    cases g
  · exact fun z => e.2 z
  rfl

theorem priorWrites (m : Nat) (b : Bool) (i : Nat) (h : i≤m) :
    Writes (state m b (4*i+6)) :=
  (activeBefore m b _ (by rw [length,Nor.depth];omega)).2.mpr (Nor.writes m true i h)

theorem loop (m : Nat) :
    iterateSource next (launchState m false) 4=launchState m false ∧
    ∀ i<4,Active (iterateSource next (launchState m false) i) := by
  have e : iterateSource next (launchState m false) 2=
      (⟨⟨3,by decide⟩,written (m+2)⟩ : Config program) := by
    rw [←Nor.back (m+1)]
    rfl
  constructor
  · rw [show 4=2+2 from rfl,Nor.plus,e,show written (m+2)=Nor.out++written (m+1) from rfl]
    simp [Nor.out,iterateSource,next,launchState,Nor.program,Nor.target] <;> decide
  intro i h
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl
  · exact ⟨(by intro z;cases z),fun v => (by have a : some false=some true := v.2;contradiction)⟩
  · exact ⟨(by intro z;cases z),fun v => (by have a : (2:Nat)=1 := congrArg Fin.val v.1;omega)⟩
  · rw [e]
    exact ⟨(by intro z;cases z),fun v => (by have a : (3:Nat)=1 := congrArg Fin.val v.1;omega)⟩
  rw [show 3=2+1 from rfl,Nor.plus,e,show written (m+2)=Nor.out++written (m+1) from rfl]
  simp [Active,Nor.out,iterateSource,next,Nor.program,Nor.target,Plan.Target.marked,halted]

theorem live (m i : Nat) : Active (iterateSource next (launchState m false) i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : i<4
    · exact (loop m).2 i l
    rw [show i=4+(i-4) by omega,Nor.plus,(loop m).1]
    exact ih _ (by omega)

theorem endless (m i : Nat) : Active (state m false i) := by
  by_cases l : i<(stem m).length
  · exact (activeBefore m false i l).1
  rw [show i=(stem m).length+(i-(stem m).length) by omega,state,Nor.atStep,Nor.plus,
    show iterateSource next _ _=_ from promoted m false]
  exact live _ _

theorem recurrent (m i : Nat) :
    Writes (state m false ((stem m).length+(4*i+1))) := by
  rw [state,Nor.atStep,Nor.plus,show iterateSource next _ _=_ from promoted m false]
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [show 4*(i+1)+1=4+(4*i+1) by omega,Nor.plus,(loop m).1]
    exact ih

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Last
