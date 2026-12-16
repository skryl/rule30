import Rule30.CopperGuardLedger

/-!
The elapsed strobe count on the actual ordinary-tick event chain
is exactly the difference in launch ages. This applies to any
Queue table.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Queue (launch panel)
open Plan (Target)
open CTS (Program Config initial next)
open Siren (after Visit)

theorem elapsed {q : Program} {m t : Nat} (c : Config q) (j : Nat)
    (e : c.phase=Queue.phase q j) (h : Visit q (Queue.install q j c.tape) m t) :
    (∀ i<m, (after c i).tape≠[]) ∧
    ∃ n, t=(panel q).P*n ∧ launch j c.tape+n=launch (j+3*m) (after c m).tape := by
  induction m generalizing c j t with
  | zero =>
    rw [Visit] at h
    exact ⟨by intro i g;omega,0,by simp [h],by simp [after,iterateSource]⟩
  | succ m ih =>
    rw [Visit] at h
    obtain ⟨a,u,g,v,rfl⟩ := h
    cases c with
    | mk i w =>
      change i=_ at e
      subst i
      change Queue.Event _ _ (Queue.install q j w) false a at g
      cases w with
      | nil => have := ((Queue.last ..).mp g).1;contradiction
      | cons b w =>
        obtain ⟨_,rfl⟩ := (Queue.step ..).mp g
        let c : Config q := ⟨Queue.phase q j,b::w⟩
        have d : (next c).tape=w++Queue.production q j b := by
          cases b <;> simp [c,next,Queue.production]
        have y : Ruler.frame (Queue.install q j c.tape)
            (Queue.ticks (Queue.data q).length (Queue.install q j c.tape) (Queue.cost q j b w))=
            Queue.install q (j+3) (next c).tape := by
          rw [Queue.ticks,(Queue.hardware ..).1,d]
          exact Queue.result ..
        rw [y] at v
        obtain ⟨l,n,a,z⟩ := ih (next c) (j+3)
          (by apply Fin.ext;exact Queue.rotation ..) v
        constructor
        · intro r g
          cases r with
          | zero => exact List.cons_ne_nil _ _
          | succ r => exact l r (by omega)
        refine ⟨Queue.cost q j b w+n,?_,?_⟩
        · rw [Queue.ticks,(Queue.hardware ..).1,a,Nat.mul_add]
        change launch j (b::w)+_=launch _ (after (next c) m).tape
        rw [←Nat.add_assoc,(Queue.crossed ..).2,←d,
          show j+3*(m+1)=j+3+3*m by omega,z]

theorem clock (p : Target) (w : Word) {m t : Nat} (h : At p w m t) :
    Live p w m ∧ ∃ n, t=(panel (target p).prog).P*n ∧
      launch 0 (encode w)+n=launch (3*m) (after (start p w) m).tape := by
  have a : input p w=Queue.install (target p).prog 0 (encode w) := Queue.encoded ..
  rw [At,a] at h
  have f : (start p w).phase=Queue.phase (target p).prog 0 := by
    apply Fin.ext
    simp [start,initial,Queue.phase]
  simpa only [Nat.zero_add] using elapsed (start p w) 0 f h

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
