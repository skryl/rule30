import Rule30.BobbinLogicDepthCarryObserve

/-! An observed toggle predicts the next scan's address and the value it will write. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

open Depth.Trace Depth.Trace.Launch

theorem joinAt (k n : Nat) (z : Row) :
    Bridge.east z (resetTick k n)=Input.entry z (2^k*(2*n+1+1)) := by
  rw [Input.entry,epoch,resetTick,beginAt,period,← Nat.mul_assoc,← Nat.mul_succ]

theorem nextClear {z : Row} (k n : Nat) (g : Admits false false (depth false false k) z)
    (i : Nat) (l : 0<i) (v : i ≤ depth false false k) :
    Bridge.east z (resetTick k n) (atDepth i)=false := by
  have h := silent (Trace.rank false false k).2.2 g (n+1) 0 i (by omega) v
  rw [cell,Bridge.zero,epoch,show 2*(n+1)=2*n+1+1 by omega,Nat.mul_succ] at h
  exact h

theorem answers {w : Row} {e : Nat} (g : Input.Controller w) (b : Input.Mark w e) :
    firstAnswer w e=(w (atDepth (e+2)) ^^ w (atDepth (e+1))) :=
  (Range.simultaneous (Input.pulse g b) (x:=w (atDepth (e+2))) (u:=w (atDepth (e+1)))
    (y:=cell w (lag e+1) (e+3)) ⟨rfl,rfl,rfl⟩).2

theorem valueAt (z : Row) (q i : Nat) :
    atSite z q i=Bridge.east z q (atDepth i) := (Bridge.site _ _ _).symm

theorem branch {z : Row} (k n : Nat) (g : Admits false false (depth false false k) z) :
    let d := depth false false k
    let q := resetTick k n
    let w := Bridge.east z q
    setting z q d=true ↔ Input.Mark w (d+1) ∧ firstAnswer w (d+1)=false := by
  let d := depth false false k
  let q := resetTick k n
  let w := Bridge.east z q
  have ctrl : Input.Controller w := by
    have f := g
    rw [← (selected k n).2] at f
    unfold w q
    rw [joinAt]
    exact Input.returnAt (readyPatch f) _
  have m : w (atDepth (d+1))=true ↔ Input.Mark w (d+1) :=
    ⟨fun u => ⟨by omega,u,fun i l v => nextClear k n g i l (by change i≤d;omega)⟩,fun u => u.one⟩
  change setting z q d=true ↔ Input.Mark w (d+1) ∧ firstAnswer w (d+1)=false
  have v : ∀a b c : Bool, gate a b c=true ↔ a=true ∧ (c ^^ b)=false := by decide
  rw [setting,valueAt,valueAt,valueAt,v,m]
  constructor
  · rintro ⟨h,l⟩
    exact ⟨h,(answers ctrl h).trans l⟩
  rintro ⟨h,l⟩
  exact ⟨h,(answers ctrl h).symm.trans l⟩

theorem conflict {z : Row} {d e : Nat} (h : Input.Mark z d) (g : Input.Mark z e) : d=e := by
  by_cases f : d<e
  · exact False.elim (Bool.noConfusion (h.one.symm.trans (g.clear d h.pos f)))
  by_cases r : e<d
  · exact False.elim (Bool.noConfusion (g.one.symm.trans (h.clear e g.pos r)))
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
