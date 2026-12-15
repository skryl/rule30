import Rule30.CompassBellCrestTempoFieldCarryTrillLocal

/-! Flips at either tap of a moving 11 test, arbitrarily late. The next launch stays valid and its selector computes XNOR of the two edited bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Two.Feedback.Five
open Fir (view)
open Ruler (frame)


variable {x : Row} {t : Nat}

set_option maxHeartbeats 3000000 in
theorem gates (e f : Bool) :
    launchAt model=true ∧ moveAt model=false ∧ model 0=true ∧
    middle model e (-3)=true ∧ middle model e (-9)=true ∧
    (∀j : Fin 4,moveAt (resume model e f j.val)=false ∧
      launchAt (resume model e f j.val)=decide (j.val=3)) ∧
    resume model e f 3 0=Recur.result (!e) (!f) := by
  cases e <;> cases f <;> decide +kernel

theorem sameCode {y : Row} (p : ∀i : Nat,i≤8 → x (-↑i)=y (-↑i)) :
    launchAt x=launchAt y ∧ moveAt x=moveAt y := by
  unfold launchAt moveAt launchBit moveBit
  dsimp only
  rw [p 0 (by decide),p 1 (by decide),p 2 (by decide),p 3 (by decide),
    p 5 (by decide),p 6 (by decide),p 8 (by decide)]
  exact ⟨rfl,rfl⟩

theorem Around.gate (g : Around x) (e f : Bool) :
    launchAt x=true ∧ moveAt x=false ∧ x 0=true ∧
    middle x e (-3)=true ∧ middle x e (-9)=true ∧
    (∀j : Nat,j≤3 → moveAt (resume x e f j)=false ∧
      launchAt (resume x e f j)=decide (j=3)) ∧
    resume x e f 3 0=Recur.result (!e) (!f) := by
  obtain ⟨a,b,c,d,u,h,r⟩ := gates e f
  obtain ⟨v,w⟩ := sameCode (x:=x) (y:=model) (fun i l => g _ (by omega) (by omega))
  rw [v,w,g 0 (by decide) (by decide),g.one _ (by decide) (by decide),g.one _ (by decide) (by decide),
    g.next _ _ (by decide) (by decide)]
  refine ⟨a,b,c,d,u,?_,r⟩
  intro j l
  obtain ⟨q,p⟩ := sameCode (x:=resume x e f j) (y:=resume model e f j)
    (fun i u => g.next _ _ (by omega) (by omega))
  rw [q,p]
  exact h ⟨j,by omega⟩

set_option maxHeartbeats 4000000 in
theorem singles (e f : Bool) (p : e≠f) :
    resume model e f 6 (-1)=false ∧ resume model e f 6 (-7)=false := by
  cases e <;> cases f <;> first | contradiction | decide +kernel

theorem Around.singles (g : Around x) (e f : Bool) (p : e≠f) :
    resume x e f 3 0=false ∧ resume x e f 6 (-1)=false ∧ resume x e f 6 (-7)=false := by
  rw [g.next _ _ (by decide) (by decide),g.next _ _ (by decide) (by decide),
    g.next _ _ (by decide) (by decide)]
  refine ⟨?_,Trill.singles e f p⟩
  rw [(gates e f).2.2.2.2.2.2]
  cases e <;> cases f <;> first | contradiction | rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
