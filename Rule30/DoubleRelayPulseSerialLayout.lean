import Rule30.DoubleRelayPulseSerialFrame
import Rule30.DoubleRelaySlopeInput

/-! The first four serial digits identify a frame in either two-input
machine. The fourth differs from the third exactly on a special frame. -/
namespace Rule30.Two.Feedback.Five.Watch.Wire.Pulse.Serial
open Rotor.Front Ruler Routing.Op
open OutPort (Digit Armed)
set_option Elab.async false


open Fold.Frame (Role)
open Fold.Fixed (Bits)
set_option maxRecDepth 3000

def special (k h : Digit) := decide (k≠h)

def tally {α : Type} (emit : Bool → Role → Bool → List α) : Log → List α
  | (q,i)::(_,j)::(_,k)::(_,h)::_::_::_::_::_::_::_::es =>
    emit (special k h) (role i j k) q++tally emit es
  | _ => []

inductive Layout : Tape → Nat → Prop where
  | nil : Layout [] 0
  | cons {r z a b c d e ds n} (p : Layout ds n) :
      Layout ((Fold.Pair.mark r z++[a,b,c,d,e])++ds) (n+1)

variable {z q : Bool} {r : Role} {ds : Tape} {n : Nat}

theorem Layout.body {u : Tape} (e : u.length=5) (p : Layout ds n) :
    Layout ((Fold.Pair.mark r z++u)++ds) (n+1) := by
  obtain ⟨a,b,c,d,v,h⟩ : ∃ a b c d v, u=[a,b,c,d,v] := by
    cases u <;> simp at e
    rename_i a u
    cases u <;> simp at e
    rename_i b u
    cases u <;> simp at e
    rename_i c u
    cases u <;> simp at e
    rename_i d u
    cases u <;> simp at e
    rename_i v u
    subst u
    exact ⟨_,_,_,_,_,rfl⟩
  rw [h]
  exact .cons p

theorem ordinary (rs : List Role) : Layout (Fold.Frame.deck rs) rs.length := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    change Layout (r.record++Fold.Frame.deck rs) (rs.length+1)
    rw [Fold.Frame.Role.record,←Fold.Pair.ordinary]
    exact Layout.body (by have a := Fold.Frame.digits r
                          rw [Fold.Frame.Role.record,List.length_append] at a
                          have b : r.tagged.length=6 := rfl
                          omega) ih

theorem tasks (ps : List Fold.Pair.Task) (g : Layout ds n) :
    Layout (Fold.Pair.tape ps++ds) (ps.length+n) := by
  induction ps with
  | nil => simpa [Fold.Pair.tape] using g
  | cons u ps ih =>
    change Layout ((u.record++Fold.Pair.tape ps)++ds) _
    rw [List.append_assoc,List.length_cons,Nat.succ_add,Fold.Pair.Task.record]
    exact Layout.body (by cases u <;> rfl) ih

theorem paired (xs ys : Bits) : Layout (Fold.Pair.payload xs ys) (Fold.Pair.total xs ys) := by
  have g := tasks (Fold.Pair.start xs (Fold.Pair.high ys) (Fold.Pair.nextBit ys) (Fold.Pair.bit ys))
    (ordinary (Fold.Frame.suffix (Fold.Pair.high ys)))
  rw [Fold.Pair.frames] at g
  exact g

end Rule30.Two.Feedback.Five.Watch.Wire.Pulse.Serial
