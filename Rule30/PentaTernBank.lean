import Rule30.PentaTernRead

namespace Rule30.Penta.Tern
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (eval compose)
open Cord (Ready symbol record beam)
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {α Q : Type} {s : Digit} {q b c : Bool} {x : Row}
variable [DecidableEq α] {S : List α} {z : Option α}

abbrev Bank (α : Type) := α → Probe α

def bank (S : List α) (g : Bank α) (L : List α) (w : Bundle α) :=
  L.flatMap (fun a => code S (g a) w)

def whereAt (S : List α) (g : Bank α) (k : α) : List α → Nat
  | [] => 0
  | a::L => if k=a then offset S (g a) else span S (g a)+whereAt S g k L

def width (S : List α) (g : Bank α) (L : List α) := (L.map (fun a => span S (g a))).sum

theorem uniform (S : List α) (g : Bank α) (L : List α) (w : Bundle α) :
    (bank S g L w).length=width S g L := by
  unfold bank width
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons,List.length_append,codeLength,ih,List.map_cons,List.sum_cons]

theorem steady (h : Covers S) (g : Bank α) (L : List α) (z : Option α) (q : Bool) :
    eval (bank S g L (bit z)) (phase q)=phase q := by
  unfold bank
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons,compose,keep h,ih]

theorem capture (h : Covers S) (g : Bank α) (k : α)
    {L : List α} (m : k∈L) (z : Option α) (q : Bool) (u : Bits) :
    (symbol (bank S g L (bit z)++u) (phase q) (whereAt S g k L)).1=answer (g k) q z := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    rw [whereAt,bank,List.flatMap_cons,←bank,List.append_assoc]


    split
    · rename_i e
      subst k
      exact measured h _ _ _ _
    rename_i e
    have f := congrFun (Cord.shifted (phase q) (code S (g a) (bit z))
      (bank S g L (bit z)++u)) (whereAt S g k L)
    rw [Cord.skip,codeLength,keep h] at f
    rw [f]
    exact ih ((List.mem_cons.mp m).resolve_left e)

theorem nextBank (h : Covers S) (g : Bank α) (z : Option α)
    (q : Bool) (u : Bits) :
    Cord.skip (symbol (bank S g S (bit z)++u) (phase q)) (width S g S)=symbol u (phase q) := by
  rw [←uniform S g S (bit z),Cord.shifted,steady h]


end Rule30.Penta.Tern
