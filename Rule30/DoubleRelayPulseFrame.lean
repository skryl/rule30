import Rule30.DoubleRelayPulseRead
import Rule30.DoubleRelayFrameInput

/-! Read an entire binary Fold computation without a time input. Walk eleven
events per record and stop on the raw judgment code. -/
namespace Rule30.Two.Feedback.Five.Watch.Wire.Pulse
open Rotor.Front Ruler Routing.Op
open OutPort (Digit Armed)
set_option Elab.async false

open Fold Fold.Frame
open Blocks (Program Report)
open Fixed (Bits gate)
set_option maxRecDepth 2600

inductive Observe : Row → Int → List Report → Prop where
  | done {x s} (h : Fold.Frame.read x s=.judge) : Observe x s (say x s)
  | step {x s t rs} (h : Fold.Frame.read x s≠.judge) (w : Wait x s 11 t)
      (a : Observe (run x t) (s-99) rs) : Observe x s (say x s++rs)

variable {x : Row} {s : Int} {rs vs : List Report} {q : Bool} {m n : Nat} {ds : Tape}

theorem Observe.unique (p : Observe x s rs) (a : Observe x s vs) : rs=vs := by
  induction p generalizing vs with
  | done h =>
    cases a with
    | done _ => rfl
    | step e _ _ => contradiction
  | step h w _ ih =>
    cases a with
    | done e => contradiction
    | step _ z b =>
      obtain rfl := w.unique z
      rw [ih b]

theorem listen (r : Observed x s n rs) (h : At m x ds q)
    (l : 11*n≤ds.length) (a : s=site m ds.length) : Observe x s rs := by
  induction r generalizing ds q with
  | done e => exact .done e
  | @step x s n vs e _ ih =>
    subst s
    obtain ⟨zs,b,p,u,d⟩ := advance (n:=11) h (by omega)
    exact .step e (wait h (by omega)) (ih p (by omega) (by omega))

theorem binary (w : Bits) :
    let m := Fold.Frame.width (upper w).length
    let x := Fold.Frame.encoder.row w
    ∃ s, East x (s+1) ∧
      Scan x s (13*m) (tm (value w)) ∧
      ∃ rs, Observe x s rs ∧ Program (Fold.begin 0 (value w)) rs (Fold.final (tm (value w))) := by
  obtain ⟨b,bs,e,p,v⟩ := prepare w
  dsimp only
  rw [Fold.Frame.row,Fold.Frame.seed,e,v]
  have h := Fold.Frame.supply (b::bs) (gate w)
  obtain ⟨rs,o,r⟩ := clocked p h
  have a := scan h
  rw [exactSize,Fold.Frame.answer _ _ p] at a
  exact ⟨_,Fold.Frame.east _ _,a,rs,listen o h (by rw [exactSize];exact Nat.le_refl _) (by rw [exactSize]),r⟩

end Rule30.Two.Feedback.Five.Watch.Wire.Pulse
