import Rule30.ForwardLoomSeamGate

/-! A one-cell intervention immediately after the data meets the
phase bit gives the entire revised execution from this point on. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

def changeOne (r : Row) : Row := fun i => if i=1 then !(r 1) else r i
def optional (r : Row) : Word := if r 0 then [r 1,r 0] else []
def wire (cs : Word) (b : Bool) (x : Nat) := cell (frame b++cs) x

variable {x : Nat} {q : Bool} (h : Holds x q) (cs : Word) (b : Bool)

include h

theorem meets :
    let z := wire cs b x
    z 0=b ∧ z 1=false ∧ z 2=q ∧ optional z=opt b ∧ run z 1 1=(b ^^ q) := by
  have a : wire cs b x 0=b := rfl
  obtain ⟨i,j,_⟩ := bank_data h (frame b++cs)
  change wire cs b x 1=false at i
  change wire cs b x 2=q at j
  refine ⟨a,i,j,?_,?_⟩
  · dsimp only
    rw [optional,a,i];cases b <;> rfl
  change localRule (wire cs b x 0) (wire cs b x 1) (wire cs b x 2)=(b ^^ q)
  rw [a,i,j];rfl

private theorem strike (s : Word) :
    run (cell (b::s) x) 1=cell s (tick b x) := by
  exact Watched.Control.one _ _ _ (fun _ => h.bits.1)

theorem switch :
    changeOne (run (wire cs b x) 1)=run (wire cs (!b) x) 1 := by
  funext i
  rw [changeOne]
  split
  · subst i
    rw [(meets h cs b).2.2.2.2,(meets h cs (!b)).2.2.2.2]
    cases b <;> cases q <;> rfl
  let v := true::true::true::(op 3++op 3++op 3++cs)
  change run (cell (b::v) x) 1 i=run (cell ((!b)::v) x) 1 i
  rw [strike h,strike h,cell,cell,build,build]
  split
  · rfl
  obtain ⟨j,e⟩ : ∃j : Nat,(i-1).toNat=j+1 := ⟨(i-1).toNat-1,by omega⟩
  rw [e,tick_next,tick_next]

theorem send_bit :
    let z := cell (op 3++(frame b++cs)) x
    let y := run z 3
    let u := run y 1
    y (-1)=(!b) ∧ y 0=true ∧ u 0=b ∧ u 1=false ∧ u 2=(!q) ∧
      optional u=opt b ∧ run u 1 1=(b ^^ (!q)) := by
  obtain ⟨a,g,f⟩ := invert h (frame b++cs)
  have v := meets g cs b
  have m : run (cell (op 3++(frame b++cs)) x) 3 0=true := by
    let r := frame b++cs
    have e : x.testBit 0=false := h.bits.1
    have s := Gap.single (tape (true::true::true::r)) false x (fun _ => e)
    have t := Gap.single (tape (true::true::r)) true (tick false x) (by simp)
    have u := Gap.single (tape (true::r)) true (tick true (tick false x)) (by simp)
    change run (build (shove (tape (true::true::true::r)) false) x) 3 0=true
    rw [((s.trans t).trans u).eq]
    rfl
  dsimp only
  rw [←run_add,f.eq]
  have r := congrFun f.eq 0
  rw [show 4=3+1 by decide,run,step,m] at r
  have d : cell (frame b++cs) a 0=b := rfl
  rw [d] at r
  simp [localRule] at r
  refine ⟨?_,m,v.1,v.2.1,v.2.2.1,v.2.2.2⟩
  simpa using congrArg Bool.not r

end Rule30.ForwardLoom.Seam
