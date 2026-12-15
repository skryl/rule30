import Rule30.TwoRenewPipelineTime

/-!
A single edit to a newly written cell can change an unbounded
sequence of real arithmetic outcomes at fixed physical times.
The initial row can be given by a computable finite encoding.
-/
namespace Rule30.Two.Renewal.Pipeline
open Binary (Word)
open Feedback.Five Feedback Recurrent

def Diverges (f : Nat → Job) (x : Row) (t j : Nat) :=
  let m := (stream f).clock j
  let a := (f j).view (frame x m)
  let b := (f j).view (afterEdit x t m)
  b.zero=(!a.zero) ∧ a.amount≠b.amount ∧ a.residual+b.residual=(f j).arg.num

variable {f : Nat → Job} {x : Row} {i : Nat} {u v : Word}

theorem Ready.lasting (h : Ready f i (frame x ((stream f).clock i)) true)
    (l : (f i).arg.low=true) (a : (f i).arg.high=u++false::v)
    (p : (f i).arg.num=1) (e : (f i).policy=3)
    (g : ∀ j, i<j → (f j).keeps) (j : Nat) (hj : i<j) :
    Diverges f x (mark f i u.length) j := by
  obtain ⟨_,_,_,_,_,o,r⟩ := h.trigger l a p e
  rw [←Job.exit,←frame_add] at o
  change Ready f (i+1) (frame x ((stream f).clock (i+1))) true at o
  rw [handoff,←date a] at r
  have b := o.opposite r g (j-(i+1))
  have lt : turnAt ((stream f).clock i) u.length<(stream f).clock (i+1) := by
    rw [turnAt,date a];omega
  have w : (stream f).clock (i+1)+span f (i+1) (j-(i+1))=(stream f).clock j := by
    have t := (stream f).grows (n:=i+1) hj
    rw [span,show i+1+(j-(i+1))=j by omega]
    omega
  dsimp only at b
  rw [←frame_add,continues _ lt,w,show i+1+(j-(i+1))=j by omega] at b
  exact b

theorem persistent {n r : Nat} (period : Repeats f n r)
    (l : (f 0).arg.low=true) (a : (f 0).arg.high=u++false::v)
    (p : (f 0).arg.num=1) (e : (f 0).policy=3)
    (g : ∀ j, 0<j → (f j).keeps) :
    let x := (install f n r).row [true]
    let t := mark f 0 u.length
    (∀ j, changeAt x t j≠run x (tick t) j ↔ j=site t) ∧
      ∀ j, 0<j → Diverges f x t j := by
  have h := compiled period true 0
  rw [phase] at h
  exact ⟨one _ _,h.lasting l a p e g⟩

end Rule30.Two.Renewal.Pipeline
