import Rule30.ForwardLoomRecallVisit

/-! Flip exactly site 1 on the tick after a raw command arrives.
This changes the entire future to that of the opposite command. -/
namespace Rule30.ForwardLoom.Recall
open Seam Watched Watched.Control

theorem flip (x : Nat) (p : Rail) (b : Bool) :
    changeOne (build p (tick b x))=build p (tick (!b) x) := by
  funext i
  rw [changeOne]
  split
  · subst i
    rw [Watched.Control.edge,Watched.Control.edge,tick_zero,tick_zero]
    cases b <;> cases x.testBit 0 <;> cases x.testBit 1 <;> rfl
  rw [build,build]
  split
  · rfl
  obtain ⟨j,e⟩ : ∃j : Nat,(i-1).toNat=j+1 := ⟨(i-1).toNat-1,by omega⟩
  rw [e,tick_next,tick_next]

variable {u : Word} {q : Bool} {n : Nat} (a : Prefix u q n)
include a

theorem arrives (v : Word) (p : Rail) (b : Bool) :
    let w := u++b::v
    let X := run (writer w p) (readTime u)
    X 0=b ∧ X 1=false ∧ X 2=q ∧ optional X=issued (after (beginAt w) (4*u.length))
      ∧ run X 1 1=(b ^^ q) := by
  obtain ⟨y,h,t⟩ := arriveBit a v p
  dsimp only
  rw [t,input]
  let X := line (frame b++frames v) p y
  have e : X 0=b := rfl
  have f : X 1=false := h.bits.1
  have g : X 2=q := h.bits.2.1
  refine ⟨e,f,g,?_,?_⟩
  · change Seam.optional X=opt b
    rw [Seam.optional,e,f];cases b <;> rfl
  change localRule (X 0) (X 1) (X 2)=_
  rw [e,f,g];rfl

theorem switch (b : Bool) (v : Word) (p : Rail) :
    changeOne (run (writer (u++b::v) p) (readTime u+1))=
      run (writer (u++(!b)::v) p) (readTime u+1) := by
  obtain ⟨y,h,t⟩ := arriveBit a v p
  rw [run_add,run_add _ (readTime u),t,t]
  let tail := true::true::true::(op 3++op 3++op 3++frames v)
  have z (d : Bool) :
      run (line (frame d++frames v) p y) 1=build (pre tail p) (tick d y) :=
    Watched.Control.one _ _ _ (fun _ => h.bits.1)
  rw [z,z,flip]

end Rule30.ForwardLoom.Recall
