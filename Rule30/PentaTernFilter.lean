import Rule30.PentaTernSwitch

namespace Rule30.Penta.Tern
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (eval compose)
open Cord (Ready symbol record beam)
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {α Q : Type} {s : Digit} {q b c : Bool} {x : Row}

variable [DecidableEq α]

abbrev Bundle (α : Type) := α → Bool
def bit (z : Option α) (a : α) := decide (z=some a)

def choose (L : List α) (f : α → Bool) : List α :=
  match L with
  | [] => []
  | a::L =>
    if a∈L then choose L f
    else if f a then a::choose L f else choose L f

def line (g : Bool → Bits) (S : List α) (f : α → Bool) (x : Bundle α) :=
  (choose S f).flatMap (fun a => g (x a))

def active (S : List α) (f : α → Bool) : Option α → Bool
  | none => false
  | some a => decide (a∈S) && f a

theorem select (g : Bool → Bits) (unit : ∀s,eval (g false) s=s)
    (S : List α) (f : α → Bool) (z : Option α) (s : Digit) :
    eval (line g S f (bit z)) s=eval (g (active S f z)) s := by
  unfold line
  induction S generalizing s with
  | nil =>
    cases z <;> simp [choose,active,unit] <;> rfl
  | cons a L ih =>
    rw [choose]
    by_cases d : a ∈ L
    · rw [if_pos d,ih]
      have h : ∀b,b∈a::L ↔ b∈L := by
        intro b
        exact List.mem_cons.trans ⟨fun u => u.elim (fun e => e.symm ▸ d) id, Or.inr⟩
      cases z <;> simp only [active,h]


    rw [if_neg d]
    cases h : f a with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,ih]
      cases z with
      | none => rfl
      | some b =>
        by_cases l : b=a
        · subst b;simp [active,h]
        simp [active,l]
    | true =>
      rw [if_pos rfl,List.flatMap_cons,compose,ih]
      cases z with
      | none => simp [bit,active,unit]
      | some b =>
        by_cases l : b=a
        · subst b;simp [bit,active,d,h,unit]
        simp [bit,active,l,unit]

def Covers (S : List α) := ∀a,a∈S

theorem value (g : Bool → Bits) (unit : ∀s,eval (g false) s=s)
    {S : List α} (h : Covers S) (f : α → Bool) (z : Option α) (s : Digit) :
    eval (line g S f (bit z)) s=eval (g (z.elim false f)) s := by
  rw [select g unit]
  cases z <;> simp [active,h _]


end Rule30.Penta.Tern
