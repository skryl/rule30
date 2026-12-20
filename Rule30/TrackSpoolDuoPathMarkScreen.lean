import Rule30.TrackSpoolDuoPathMarkSlice

/-! Read every mask on a possibly edited row. Only the field
preceding the gate is needed for an individual output slot. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Mark.Slice
open DoubleRelay.Bobbin Track
open HiddenTile.Ivy.Fifo (Word)
open Quad (Q code token)
open Cross (cross)
set_option Elab.async false
set_option maxHeartbeats 350000

variable {α : Type} {a : Alphabet α} {r i k s : Nat} {q d : Q}
    {y : Row} {z : Int} {t : Sym α} {w : Word}
    {f : Table α} {u : Sym α → Action} {v : List (Sym α)}

def paints (a : Alphabet α) (r : Nat) (t : Sym α) :=
  field r (a.place t) (List.range (a.B/2))

theorem seen (g : Slice y s z q (paints a r t)) (l : k<a.B/2) (h : i<r) (b : Bool) :
    tap y s z r k d i b=(b && decide (q=d ∧ a.place t=k)) := by
  have e : (List.range (a.B/2))[k]?=some k := by simp [l]
  have c := ((index (m:=a.place t) g e).segmentAt h).pairAt
    (r:=4) (k:=Quad.shift d true) (b:=decide (a.place t=k)) (Nat.mod_lt _ (by decide))
  have u := Quad.switch (Quad.turn q (Quad.shift d true)) (decide (a.place t=k))
  cases b
  · exact Option.some.inj ((c 18 (by rw [Quad.tokenWidth];decide)).symm.trans u.2.2.2)
  have j := Option.some.inj ((c 35 (by rw [Quad.tokenWidth];decide)).symm.trans u.2.1)
  have p := Quad.rotateTo q d (decide (a.place t=k)) true
  simp only [↓reduceIte,decide_eq_true_eq] at p j
  rw [p] at j
  exact j

theorem material (g : Slice y s z q (paints a r t)) (l : k<a.B/2)
    (h : w.length<r) (d : Q) :
    packet y s z r k d w=if q=d ∧ a.place t=k then w else [] := by
  rw [packet,seen g l (show 0<r by omega)]
  simp only [Bool.true_and,decide_eq_true_eq]
  split
  · rename_i e
    apply List.ext_getElem (by simp)
    intro i u h₀
    rw [List.getElem_ofFn,seen g l (by simp;omega),decide_eq_true e,Bool.and_true];rfl
  rfl

theorem marked (g : Slice y s z q (paints a r t)) (l : k<a.B/2) (h : Fits f r) :
    group a r y s z f k=if a.place t=k then f q t else [] := by
  have e (d : Q) := material g l (h d (symbol a k)) d
  simp only [group,e]
  by_cases p : a.place t=k
  · subst k
    rcases q with ⟨i,j⟩
    cases i <;> cases j <;> simp [named]
  simp [p]

theorem decoded (g : Slice y s z q (paints a r t)) (h : Fits f r) :
    Duo.read a r y s z f=f q t :=
  onlyOne (a.inside t) (fun _ l => marked g l h)

theorem complete (g : Slice y s z q (strip a r u v)) (h : Fits f r) :
    display a r y s z f v.length=output u f q v := by
  induction v generalizing z q with
  | nil => rfl
  | cons t v ih =>
    have e := jump (v:=strip a r u v) g (act _ _ _ q t)
    rw [unitWidth] at e
    have d := head (u:=unit a r u t) (v:=strip a r u v) g
    have k : Slice y s z q (paints a r t) := head (v:=gate (u t)) d
    rw [List.length_cons,display,decoded k h,Duo.next,ih e,output]

end Rule30.TrackSpool.Duo.Twins.Path.Mark.Slice
