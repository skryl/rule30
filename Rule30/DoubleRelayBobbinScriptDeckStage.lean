import Rule30.DoubleRelayBobbinScriptDeckCell

/-! Primitive scan, parity transport and readiness on arbitrary item lists. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Deck
open Track (Kind Controller Ready kind count sweep)
open Weave.Counter (Move Path Safe)
set_option Elab.async false

variable {Q : Type}

def marks (d : Option Axis) (u : Bank) := (u.filter (hit d)).length
def odd (n : Nat) := decide (n%2=1)

def scan (d : Option Axis) (q : Bool) : Bank → Bank
  | [] => []
  | a::u => let t := q ^^ hit d a
            sift d t a :: scan d t u

def finishBit (d : Option Axis) (q : Bool) : Bank → Bool
  | [] => q
  | a::u => finishBit d (q ^^ hit d a) u

theorem marks_cons (d : Option Axis) (a : Item) (u : Bank) :
    marks d (a::u)=marks d u+(if hit d a then 1 else 0) := by
  rw [marks,List.filter_cons,marks]
  cases hit d a <;> simp

theorem marks_append (d : Option Axis) (u v : Bank) : marks d (u++v)=marks d u+marks d v := by
  rw [marks,List.filter_append,List.length_append]
  rfl

theorem parity (d : Option Axis) (q : Bool) (u : Bank) : finishBit d q u=(q ^^ odd (marks d u)) := by
  induction u generalizing q with
  | nil => cases q <;> rfl
  | cons a u ih =>
    rw [finishBit,ih,marks_cons]
    have h (n : Nat) : odd (n+1)=(!(odd n)) := by
      apply Bool.eq_iff_iff.mpr
      simp [odd]
      omega
    cases hit d a <;> simp [h]

def load (q : Q) (u v : Bank) : List (Cell Q) :=
  u.map (.plain q) ++ .seam q :: v.map (.plain q)

def checked (q : Q) (u v : Bank) (b : Bool) : List (Cell Q) :=
  u.map (.held q) ++ .report q b :: v.map (.held q)

theorem active (q : Q) (u v : Bank) : load q u v≠[] := by simp [load]

theorem loadedKind (p : Program Q) (q : Q) (u v : Bank) :
    kind (controller p) (load q u v)=mode (p q) := by cases u <;> rfl

theorem checkedKind (p : Program Q) (q : Q) (u v : Bank) (b : Bool) :
    kind (controller p) (checked q u v b)=.broadcast := by cases u <;> rfl

theorem flags (p : Program Q) (q : Q) (u v : Bank) :
    count (controller p) (load q u v)=marks (select (p q)) u+marks (select (p q)) v := by
  have f (x : Bank) :
      ((x.map (Cell.plain q)).filter (controller p).flag).length=marks (select (p q)) x := by
    induction x with
    | nil => rfl
    | cons a x ih =>
      rw [List.map_cons,List.filter_cons,marks_cons]
      rw [show (controller p).flag (.plain q a)=hit (select (p q)) a from rfl]
      cases hit (select (p q)) a <;> simp [ih]
  rw [count,load,List.filter_append,List.filter_cons,
    show (controller p).flag (.seam q)=false from rfl,if_neg (by decide),
    List.length_append,f,f]

theorem ready (p : Program Q) (q : Q) (u v : Bank)
    (h : marks (select (p q)) u=marks (select (p q)) v) :
    Ready (controller p) (load q u v) := by
  rw [Ready,loadedKind,flags,h]
  refine ⟨active _ _ _,?_,fun _ => by omega,?_⟩
  · intro x a
    simp only [load,List.mem_append,List.mem_map,List.mem_cons] at a
    rcases a with ⟨_,_,rfl⟩|rfl|⟨_,_,rfl⟩ <;> rfl
  intro e
  cases t : p q <;> rw [t] at e <;> contradiction

end Rule30.DoubleRelay.Bobbin.Script.Deck
