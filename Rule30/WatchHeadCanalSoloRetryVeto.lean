import Rule30.WatchHeadCanalSoloRetryStation

/-! On the third attempt only one generated cell matters.
A diagnostic edit of that one bit can force or prevent the alarm. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Retry
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)

def edit (x : Row) (j : Int) (b : Bool) : Row :=
  fun i => if i=j+38 then b else x i

def rerun (x : Row) (j : Int) (b : Bool) (t : Nat) :=
  if t<33 then run x t else run (edit (run x 33) (j+3) b) (t-33)

variable {x : Row} {j : Int} {idle v f : Bool}

theorem generated (h : Prefix x j 59 (program idle false false v)) :
    run x 33 (j+41)=(v == idle) := by
  have e := (terminal h).packet 38 (by decide)
  have g : ∀u b : Bool,(fuse (u != b)).testBit 38=(u == b) := by decide +kernel
  rw [g,show j+3+↑(38:Nat)=j+41 by omega] at e
  exact e.symm

theorem edited (h : Prefix x j 40 (fuse f)) (b : Bool) :
    Prefix (edit x j b) j 40 (fuse (!b)) := by
  refine ⟨?_,?_⟩
  · intro i l;rw [edit,if_neg (by omega),h.west i l]
  intro i l
  have z : ∀u v,∀a : Fin 40,(fuse (!v)).testBit a.val=
      if a.val=38 then v else (fuse u).testBit a.val := by decide +kernel
  have q : (fuse (!b)).testBit i=if i=38 then b else (fuse f).testBit i := z f b ⟨i,l⟩
  rw [q,edit,h.packet i l]
  by_cases r : i=38
  · rw [if_pos r,if_pos (by omega)]
  rw [if_neg r,if_neg (by omega)]

theorem prevent (h : Prefix x j 59 (program idle false false v)) (l : 44≤j) (t : Nat) :
    rerun x j true t 0=beatAt j t 0 := by
  rw [rerun];split
  · exact h.shield t 0 (by omega)
  have u := edited (terminal h) true
  by_cases q : t<44
  · rw [u.shield _ _ (by omega)]
    unfold beatAt Steer.wall Steer.base;congr 2;omega
  have g := Gate.quiet _ _ (by omega : 11≤j+3+1) (stop u) (t-44)
  rw [←run_add,show 11+(t-44)=t-33 by omega] at g
  rw [g]
  unfold beatAt Steer.wall Steer.base;congr 2;omega

theorem intervene (h : Prefix x j 59 (program idle false false v))
    (l : 137≤j) (b : Bool) :
    (∃t,rerun x j b (t+137) 0 ≠ rerun x j b t 0) ↔ b=false := by
  cases b
  · obtain ⟨u,r⟩ := later ((fire (edited (terminal h) false)).report (by omega))
    refine ⟨fun _ => rfl,fun _ => ⟨33+u,?_⟩⟩
    rw [rerun,rerun,if_neg (by omega),if_neg (by omega),
      show 33+u+137-33=u+137 by omega,show 33+u-33=u by omega]
    exact r
  constructor
  · rintro ⟨t,e⟩
    apply False.elim
    apply e
    rw [prevent h (by omega),prevent h (by omega)]
    unfold beatAt Steer.wall Steer.base;congr 2;omega
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Retry
