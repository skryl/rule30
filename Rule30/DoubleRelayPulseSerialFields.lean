import Rule30.DoubleRelayPulseSerialLayout

/-! Read a complete record from the digit stream. Only the current gate
and first four digits are needed to emit this frame's instructions. -/
namespace Rule30.Two.Feedback.Five.Watch.Wire.Pulse.Serial
open Rotor.Front Ruler Routing.Op
open OutPort (Digit Armed)
set_option Elab.async false


open Fold.Frame (Role)
open Fold.Pair (mark)
set_option maxRecDepth 2800

variable {z q : Bool} {r : Role} {ds : Tape} {n m : Nat} {x : Row}

theorem test (b z : Bool) : special (Fold.Fixed.digit b) (Fold.Fixed.digit (Fold.Pair.flip z b))=z := by
  cases b <;> cases z <;> rfl

theorem fields {α : Type} (f : Bool → Role → Bool → List α)
    (r : Role) (z q : Bool) (a b c d e : Digit) (ds : Tape) :
    let us := mark r z++[a,b,c,d,e]
    tally f (log (us++ds) q)=f z r q++tally f (log ds (flow us q)) := by
  have g : Fold.Frame.decode r.code.1 r.code.2.1 r.code.2.2=r := by cases r <;> rfl
  simp only [mark,Fold.Pair.header,Fold.Pair.prefix3,List.cons_append,List.nil_append,
    log,tally,flow,test,Fold.Pair.i,Fold.Pair.j,Fold.Pair.k,code,g]

theorem Layout.split (g : Layout ds (n+1)) (h : At m x ds q) :
    let s := site m ds.length
    ∃ ys b, Layout ys n ∧ At m (run x 143) ys b ∧ site m ys.length=s-99 ∧
    ∀ {α : Type} (f : Bool → Role → Bool → List α),
      tally f (log ds q)=f (Fold.Pair.special x s) (Fold.Frame.read x s) (x s)++
        tally f (log ys b) := by
  cases g with
  | @cons r z a b c d e ys _ p =>
    let us := mark r z++[a,b,c,d,e]
    have l : us.length=11 := rfl
    have t := Fold.consume (ds:=us) (rs:=ys) h
    rw [l] at t
    refine ⟨ys,flow us q,p,t,?_,?_⟩
    · change site m ys.length=site m (us++ys).length-99
      rw [List.length_append,l]
      unfold site Window.center
      omega
    intro α f
    rw [h.bit,fields]
    rw [List.append_assoc] at h ⊢
    have i := Fold.Pair.identify h
    rw [i.1,i.2]

end Rule30.Two.Feedback.Five.Watch.Wire.Pulse.Serial
