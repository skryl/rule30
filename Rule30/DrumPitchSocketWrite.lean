import Rule30.DrumPitchSocketTrial

/-! Changing either active pin affects the future orbit. The public interface uses the local frame at the chosen slot, with all times relative to that slot. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta

def edited (p : Policy) (n : Nat) (u : Data) (tail : Row) (j : Nat) (v : Data) :=
  patch (Tern.frame (row p n u tail) (due n j)) (turn (lane p j) v)

theorem onward (p : Policy) (n : Nat) (u : Data) (tail : Row) (j : Nat)
    (e : active (mode p j)=true) (v : Data) (d : Nat) :
    Fresh p n (j+d) (Tern.frame (edited p n u tail j v) (due n d)) v :=
  ((epoch p n u tail j).write e v).later d

theorem output (p : Policy) (n : Nat) (u : Data) (tail : Row) (j : Nat)
    (e : active (mode p j)=true) (v : Data) (d k : Nat) (l : k≤n) :
    let x := edited p n u tail j v
    Tern.pin x (due n d)=expected p (j+d) v ∧
    Tern.lamp x (issue n d k)=expected p (j+d) v := by
  have h := onward p n u tail j e v d
  refine ⟨h.arrival,?_⟩
  have z := ((h 0).lamps (k:=k) (by omega)).2
  rw [decide_eq_true l,Bool.true_and] at z
  rw [issue,← atLamp,compose,atLamp]
  exact z

theorem regenerate (p : Policy) (n : Nat) (u : Data) (tail : Row) (j : Nat)
    (e : active (mode p j)=true) (v : Data) (d : Nat) (a : active (mode p (j+d+1))=true) :
    let x := Tern.frame (edited p n u tail j v) (due n (d+1))
    let t := turn (lane p (j+d+1)) v
    x (-1)=front t ∧ x 2=rear t ∧ x 4=status t := by
  have h := (onward p n u tail j e v d).next
  dsimp only
  rw [due,Nat.mul_succ,compose]
  exact ⟨((h.1 0).open a).pins.1,h.1.rear a,h.2 a⟩

def addr (r : Bool) : Int := if r then 2 else -1

theorem result : ∀r s u,
    let a := turn r u
    let b := turn r (reverseAt s u)
    front b=(if r=s then !front a else front a) ∧ rear b=(if r=s then rear a else !rear a) :=
  by decide +kernel

theorem oneSite (p : Policy) (n : Nat) (u : Data) (tail : Row) (j : Nat)
    (e : active (mode p j)=true) (s : Bool) :
    edited p n u tail j (reverseAt s u)=
      toggle (Tern.frame (row p n u tail) (due n j)) (addr (xor (lane p j) s)) := by
  let x := Tern.frame (row p n u tail) (due n j)
  let r := lane p j
  have t := input p n u tail j e
  change patch x (turn r (reverseAt s u))=toggle x (addr (xor r s))
  have h : x (-1)=front (turn r u) := t.1
  have z : x 2=rear (turn r u) := t.2.1
  funext i
  rw [patch,EdgeTrain.put,EdgeTrain.put,toggle,(result r s u).1,(result r s u).2]
  by_cases a : r=s
  · subst s
    simp only [Bool.xor_self,addr,Bool.false_eq_true,if_false,if_true]
    by_cases b : i=2
    · subst i;simp [z]
    by_cases c : i= -1
    · subst i;simp [h]
    simp [b,c]
  have v : xor r s=true := (show ∀r s : Bool,r≠s → xor r s=true by decide +kernel) r s a
  rw [v,addr,if_pos rfl,if_neg a,if_neg a]
  by_cases b : i=2
  · subst i;simp [z]
  by_cases c : i= -1
  · subst i;simp [h]
  simp [b,c]

theorem reaction (p : Policy) (n : Nat) (u : Data) (tail : Row) (j : Nat)
    (e : active (mode p j)=true) (s : Bool) (d k : Nat) (l : k≤n) :
    let y := toggle (Tern.frame (row p n u tail) (due n j)) (addr (xor (lane p j) s))
    let v := xor (expected p (j+d) u) (active (mode p (j+d)) && decide (s=lane p (j+d)))
    Tern.pin y (due n d)=v ∧ Tern.lamp y (issue n d k)=v := by
  have h := output p n u tail j e (reverseAt s u) d k l
  rw [oneSite p n u tail j e,expected,effect] at h
  dsimp only
  unfold expected
  cases hh : active (mode p (j+d)) <;> simpa [hh] using h

end Rule30.DrumPitch.Carry.Duplex.Socket
