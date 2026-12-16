import Rule30.CopperGuardTwoCode

/-!
The real Queue move lengths from the mounted initial row at every
successive command. The relation tracks an elapsed count of strobes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
open Pulse (Word)
open CTS (Config)

def device (w : Word) := sender (slot w.length) (date w.length) (data (payload w))
def input (w : Word) := cut (slot w.length) (date w.length) (data (payload w))
def current (w : Word) (i : Nat) := Siren.after (source w) i
def Visit (w : Word) (i t : Nat) :=
  (∀ j<i, ¬CTS.halted (current w j)) ∧
  (current w i).phase=Queue.phase prog (3*i) ∧
  Queue.launch 0 (data (payload w))+t=Queue.launch (3*i) (current w i).tape

theorem successor (w : Word) (i : Nat) : current w (i+1)=CTS.next (current w i) := by
  rw [current,Siren.add];rfl

theorem begin (w : Word) : Visit w 0 0 := by
  refine ⟨by omega,?_,rfl⟩
  apply Fin.ext
  simp [current,source,CTS.initial,Queue.phase,Siren.after,iterateSource]

variable {w : Word} {i t : Nat}

theorem board (g : Visit w i t) :
    q.after (input w) t=(device w).deck (3*i) (current w i).tape := by
  rw [input,prepared]
  change (device w).q.after ((device w).row (Queue.launch 0 (data (payload w)))) t=_
  rw [←(device w).add,g.2.2]
  rfl

theorem state (g : Visit w i t) :
    (device w).State (current w i) (q.after (input w) t) :=
  ⟨_,g.2.1,board g⟩

theorem available (g : Visit w i t) :
    (∃ d, (device w).Move prog.size (Queue.data prog).length (q.after (input w) t) d) ↔
      ¬CTS.halted (current w i) :=
  ((device w).transition ⟨rfl,rfl⟩ (state g)).1

theorem step (g : Visit w i t) (l : ¬CTS.halted (current w i)) :
    ∃ a, 0<a ∧
      (∀ d, (device w).Move prog.size (Queue.data prog).length (q.after (input w) t) d ↔ d=a) ∧
      Visit w (i+1) (t+a) := by
  have a := g.2.2
  have b := g.2.1
  have u : ∀ j<i+1, ¬CTS.halted (current w j) := by
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | y
    · exact l
    exact g.1 _ y
  rw [board g]
  unfold Visit
  rw [successor]
  cases e : current w i with
  | mk k v =>
    rw [e] at a b l
    change k=Queue.phase prog (3*i) at b
    subst k
    cases v with
    | nil => exact False.elim (l rfl)
    | cons c v =>
      have y := Queue.crossed prog (3*i) c v
      refine ⟨_,y.1,(device w).move ⟨rfl,rfl⟩ _ _ _,u,?_,?_⟩
      · rw [Nat.mul_succ]
        exact Fin.ext (Queue.rotation prog _)
      rw [←Nat.add_assoc,a,y.2,Nat.mul_succ]
      cases c <;> simp [CTS.next,Queue.production]

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
