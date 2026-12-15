import Rule30.ForwardLoomFunnelWords

/-! The raw commands, including all intermediate no-writes,
the generation of the singleton, and its own subsequent append. -/
namespace Rule30.ForwardLoom.Funnel
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)

def task (xs : Word) (v : Bool) := CTS.initial program (words xs v)
def stage (xs : Word) (v : Bool) (i : Nat) := Flare.Focus.Path.state program (words xs v) i
def token (v : Bool) : CTS.Config program :=
  ⟨⟨2,by decide⟩,if v then [true] else []⟩
def train (k : Nat) : CTS.Config program :=
  ⟨⟨3,by decide⟩,List.replicate (k+2) true⟩

variable (xs : Word) (v : Bool)

theorem four (a : Bool) (i : Nat) : stage (a::xs) v (4+i)=stage xs v i := by
  have e : stage (a::xs) v 4=task xs v := by
    cases a <;>
      simp [stage,Flare.Focus.Path.state,iterateSource,CTS.initial,CTS.next,program,words,task] <;>
      decide
  unfold stage Flare.Focus.Path.state at *
  rw [Flare.Focus.Path.plus,e]
  rfl

theorem ordinary (i : Nat) (g : i<size xs.length) :
    (stage xs v i).tape=(words xs v).drop i ∧ ¬target.marked (stage xs v i) := by
  induction xs generalizing i with
  | nil =>
    change i<2 at g
    match i with
    | 0 => exact ⟨rfl,fun h => (by decide : (0:Nat)≠2) (congrArg Fin.val h.1)⟩
    | 1 => exact ⟨rfl,fun h => (by decide : (1:Nat)≠2) (congrArg Fin.val h.1)⟩
  | cons a xs ih =>
    match i with
    | 0 => exact ⟨rfl,fun h => (by decide : (0:Nat)≠2) (congrArg Fin.val h.1)⟩
    | 1 =>
      cases a <;> refine ⟨?_,fun h => (by decide : (1:Nat)≠2) (congrArg Fin.val h.1)⟩ <;>
        simp [stage,Flare.Focus.Path.state,iterateSource,CTS.initial,CTS.next,program,words]
    | 2 =>
      cases a <;> refine ⟨?_,fun h => Bool.false_ne_true (Option.some.inj h.2)⟩ <;>
        simp [stage,Flare.Focus.Path.state,iterateSource,CTS.initial,CTS.next,program,words]
    | 3 =>
      cases a <;> refine ⟨?_,fun h => (by decide : (3:Nat)≠2) (congrArg Fin.val h.1)⟩ <;>
        simp [stage,Flare.Focus.Path.state,iterateSource,CTS.initial,CTS.next,program,words]
    | i+4 =>
      rw [Nat.add_comm i 4,four]
      rw [List.length_cons] at g
      have h := ih i (by unfold size at *;omega)
      rw [Nat.add_comm 4 i]
      exact h

theorem entered : stage xs v (size xs.length)=token v := by
  induction xs with
  | nil => cases v <;> rfl
  | cons a xs ih =>
    rw [List.length_cons,show size (xs.length+1)=4+size xs.length by unfold size;omega,
      four,ih]

theorem generated : stage xs true (size xs.length+1)=train 0 := by
  rw [stage,Flare.Focus.Path.successor,←stage,entered]
  rfl

theorem available : Flare.Focus.Path.live program (words xs v) (size xs.length) := by
  intro i h
  change (stage xs v i).tape≠[]
  rw [(ordinary xs v i h).1]
  intro e
  have a := congrArg List.length e
  rw [List.length_drop,length,List.length_nil] at a
  omega

theorem active : Flare.Focus.Path.live program (words xs true) (size xs.length+1) := by
  intro i h
  by_cases y : i<size xs.length
  · exact available xs true i y
  rw [show i=size xs.length by omega,←stage,entered]
  exact fun g => (by decide : [true]≠[]) g

end Rule30.ForwardLoom.Funnel
