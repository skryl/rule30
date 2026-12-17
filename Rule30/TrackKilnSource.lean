import Rule30.TrackKilnArray

/-!
The physical records agree with the literal tagged tape, in order,
without decoding symbols from register states. The proof applies to
any payload P of the eight-phase table. Rule five is dormant in these
two passes.
-/
namespace Rule30.TrackKiln
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Plan Planes
set_option Elab.async false

def source := Track.Shape.launch
def after (P w : Word) (n : Nat) := iterateSource CTS.next (source P w) n
def ledger (w : Word) := w.flatMap Y

theorem ledger_length (w : Word) : (ledger w).length=12*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [ledger,List.flatMap_cons,List.length_append,←ledger,ih,
      (widths false a).2.2.2,List.length_cons,Nat.mul_succ]
    omega

theorem middle (P w : Word) :
    Weave.middle (Weave.stream (Track.machine P).compile (false,w))=ledger w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [Weave.middle,Weave.stream,List.flatMap_cons,List.flatMap_append,ledger] at ih ⊢
    rw [ih]
    cases a <;> rfl

theorem sourceWrite (P w : Word) :
    (after P w (8*w.length)).tape=ledger w := by
  change (iterateSource CTS.next
    (Weave.start (Track.machine P).compile (false,w)) (8*(false,w).2.length)).tape=_
  rw [Weave.middleAt]
  exact middle P w

theorem sourceRead (P w : Word) :
    after P w (20*w.length)=Weave.start (Track.machine P).compile
      (decide (w.length%2=1),Track.thin w) := by
  have cost : Weave.cost (Track.machine P).compile (false,w)=20*w.length := by
    rw [Weave.cost,middle,ledger_length]
    dsimp
    omega
  rw [after,←cost]
  change iterateSource CTS.next (Weave.start (Track.machine P).compile (false,w)) _=_
  rw [Weave.step,Weave.Machine.exactly,Track.halve]

/-- The timing of individual commands belongs to the source. The Rule 30
array evaluates all letters in parallel, in two physical stages. -/
theorem slots (P w : Word) (i : Nat) (a : Bool) (h : w[i]?=some a) :
    Track.Fires (source P w) a.toNat (8*i+a.toNat) ∧
    Track.Fires (source P w) (4*(i%2)+2+a.toNat) (8*w.length+(12*i+2+a.toNat)) ∧
    slice (load w) (site i+44) 8=X a ∧
    slice (run (load w) 17) (site i+35) 12=Y a ∧
    slice (run (load w) 30) (site i+30) 8=output (allow i) a := by
  refine ⟨?_,Track.Shape.second_fires P h,ordinary (enters w i a h)⟩
  have u := Track.Shape.first_fires P false h
  rw [show 4*false.toNat+a.toNat=a.toNat by simp] at u
  exact u

theorem passes (P w : Word) :
    sample (load w) 68 8 44 w.length=(source P w).tape ∧
    sample (run (load w) 17) 68 12 35 w.length=(after P w (8*w.length)).tape ∧
    sample (run (load w) 30) 136 8 30 ((w.length+1)/2)=(after P w (20*w.length)).tape := by
  have h := enters w
  rw [sourceWrite,sourceRead,←Track.thin_length]
  have e := h.stage.next.collect
  rw [←run_add] at e
  exact ⟨h.start.collect,h.stage.record.collect,e⟩

end Rule30.TrackKiln
