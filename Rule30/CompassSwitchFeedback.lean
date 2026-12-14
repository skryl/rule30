import Rule30.CompassSwitchRead

/-!
Two separate checks of the data path. Comparing the two legitimate
seed rows tests selection of the net drift. A single-site diagnostic
on H during the decision phase isolates its effect on later carries.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Switch
open Ruler

theorem start (u : Bool) : install ⟨true,!u,0⟩=seed u := by
  have h : locate u 0=⟨true,!u,0⟩ := by cases u <;> decide
  rw [← h,install,locate.trend,locate.rank,world.zero]

theorem opposite (n : Nat) :
    (∀ j, j≠5 → seed true j=seed false j) ∧ seed true 5≠seed false 5 ∧
    run (seed true) (64*(4*n))=install ⟨true,false,2*n⟩ ∧
    run (seed false) (64*(4*n))=install ⟨true,true,-(2*n:Int)⟩ := by
  refine ⟨seed.mode false,by decide,?_,?_⟩ <;>
    rw [← start,forever,drift] <;> simp [orient,trend,State.c]

def flip (x : Row) (j : Int) : Row := fun k => if k=j then !x k else x k

private theorem stable {x : Row} {j : Int} {v : Nat} (a : Strip x 8 v) (h : j<8) :
    Strip (flip x j) 8 v := by
  intro i
  rw [flip,if_neg (by omega),a]

private theorem toggled (x : Row) :
    raw (flip x 6)={raw x with h := !(raw x).h} ∧
    raw (flip x 7)={raw x with c := !(raw x).c} := by
  simp [flip,raw]

/-- Diagnostic from any armed launch. Changing only the low bit C
changes H at +50 and B at +64. The old B survives until the decision. -/
theorem select {x : Row} (a : Armed x) :
    let y := flip x 7
    (raw (frame y 50)).h=(!(raw (frame x 50)).h) ∧
    (raw (frame y 50)).b=(raw (frame x 50)).b ∧
    (raw (frame y 64)).b=(!(raw (frame x 64)).b) := by
  dsimp only
  have g : Armed (flip x 7) := stable a (by decide)
  rw [(decision a).2,(decision g).2,(pass a).2,(pass g).2,(toggled _).2]
  cases raw x with
  | mk c h b d => cases h <;> cases b <;> cases c <;> exact ⟨rfl,rfl,rfl⟩

/-- Diagnostic from any mid-pass state. Changing H alone reverses the
new B without changing the current count. One step later it changes D. -/
theorem use {x : Row} (a : Decided x) :
    let y := flip x 6
    let p := raw (frame x 14)
    let q := raw (frame y 14)
    q.b=(!p.b) ∧ q.c=p.c ∧ q.d=p.d ∧
    (raw (frame y 78)).d=(!(raw (frame x 78)).d) := by
  dsimp only
  have g : Decided (flip x 6) := stable a (by decide)
  rw [show 78=14+64 by decide,add,add,(pass (command a).1).2,(pass (command g).1).2,
    (command a).2,(command g).2,(toggled _).1]
  cases raw x with
  | mk c h b d => cases h <;> cases b <;> cases c <;> cases d <;> decide

end Rule30.Rotor.Front.Pair.Compass.Switch
