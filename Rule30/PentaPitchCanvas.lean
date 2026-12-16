import Rule30.PentaPitchMark

namespace Rule30.Penta.Pitch
open Rule30.Two.Feedback
open Five (Device Live Held eval act compose)
open Tern (phase Bits)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y z : Row} {q b r t : Bool} {s : Digit} {i k R : Nat}
open Triad (Token)
open Counter (Program)
variable {Q : Type} {p : Program Q}
variable {α : Type} {u : Option α} {a : α} {L : List (Option α)}

def canvas (n : Nat) (f : α → Nat) (L : List (Option α)) := L.flatMap (mark n f)

variable {n : Nat} {f : α → Nat}

theorem canvasLength (h : ∀a,f a<n) (L : List (Option α)) :
    (canvas n f L).length=n*L.length := by
  induction L with
  | nil => simp [canvas]
  | cons u L ih =>
    rw [canvas,List.flatMap_cons,List.length_append,markLength h,←canvas,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem erased (n : Nat) (f : α → Nat) (L : List (Option α)) :
    strip (canvas n f L)=strip L := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [canvas,List.flatMap_cons,stripSum,markOne,←canvas,ih]
    cases u <;> rfl

theorem hit (h : ∀a,f a<n) (L : List (Option α)) (a : α) (k : Nat) :
    (canvas n f L)[k]?=some (some a) ↔
      ∃i,L[i]?=some (some a) ∧ k=n*i+f a := by
  induction L generalizing k with
  | nil => simp [canvas]
  | cons u L ih =>
    rw [canvas,List.flatMap_cons,←canvas]
    constructor
    · intro e
      by_cases l : k<n
      · rw [List.getElem?_append_left (by rwa [markLength h]),markRead] at e
        exact ⟨0,by rw [List.getElem?_cons_zero,e.1],by simpa using e.2⟩

      rw [List.getElem?_append_right (by rw [markLength h];omega),markLength h,ih] at e
      obtain ⟨i,g,d⟩ := e
      exact ⟨i+1,g,by rw [Nat.mul_succ];omega⟩
    rintro ⟨_|i,g,d⟩
    · rw [Nat.mul_zero,Nat.zero_add] at d
      rw [List.getElem?_append_left (by rw [markLength h,d];exact h a),markRead]
      exact ⟨Option.some.inj g,d⟩
    rw [Nat.mul_succ] at d
    rw [List.getElem?_append_right (by rw [markLength h];omega),markLength h,ih]
    exact ⟨i,g,by omega⟩


end Rule30.Penta.Pitch
