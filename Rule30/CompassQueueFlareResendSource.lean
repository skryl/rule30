import Rule30.CompassQueueFlareResend

/-! The raw Queue reader sees an infinite series of repeated marks
when initialized high. Its tap sequence is external.
The generated child physically copies the input in both cases. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend

open Fast (Clock Top)
open Center.Reverse (word short)
open Center (word_bit)
open Rounds (waits due testFlip)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false

open Focus.Path (state elapsed)
open Retry.Anchor.Duet (Site located)

variable (n : Nat) (b : Bool) (i : Nat)

theorem steady : state program [true] i=CTS.initial program [true] := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Focus.Path.successor,ih];rfl

theorem live : Focus.Path.live program [true] i := by
  intro j _ h
  rw [steady] at h
  contradiction

theorem marks : target.marked (state program [b] i) ↔ b=true := by
  cases b with
  | true => rw [steady];unfold Plan.Target.marked;decide
  | false =>
    refine iff_of_false ?_ (by decide)
    cases i with
    | zero => unfold Plan.Target.marked;decide
    | succ i =>
      rw [Nat.add_comm,state,Focus.Path.plus]
      exact Queue.silent (p:=target) (by rfl) i

theorem report : (clock n b).RawReport [1] 0 i 0 ↔ b=true :=
  ((clock n b).rawMarkedStep (p:=target) (loaded n b)
    ((clock n b).start (w:=[b]) rfl) i).symm.trans (marks b i)

def age (i : Nat) := elapsed program [true] i
def date (i : Nat) := 2*age i

theorem launchAt : (clock n true).E+age i=launch (3*i) [true] := by
  have e := (Focus.Path.reaches (live i)).2
  rw [steady] at e
  exact e

theorem schedule : date i+14=14*8^i := by
  have g := launchAt 0 i
  rw [formula,Nat.pow_mul] at g
  change 7+age i=8^i*7 at g
  rw [date]
  omega

theorem regenerates :
    let q := clock n true
    q.parse (q.row (age i)) (3*i) [true]=true ∧
    q.table 1 (q.row (age i))=[true] ∧
    ∃ t,0<t ∧ (∀ d,q.RawMove [1] (q.row (age i)) d ↔ d=t) ∧
      age i+t=age (i+1) := by
  obtain ⟨_,h,t,l,d,e,_⟩ := Focus.Path.move (loaded n true) (w:=[true]) rfl (live (i+1))
  rw [steady] at h
  exact ⟨h,(clock n true).rawRead (loaded n true) _,t,l,d,e⟩

theorem physical :
    let q := clock n true
    Site q (age i) (3*i) (date i) (q.tap (3*i+1)+↑(date i)) :=
  located (launchAt n i) rfl rfl

theorem retry : Site (clock n true) 49 3 98 (site n+113) := by
  have e : (clock n true).tap (3*1+1)+↑(date 1)=site n+113 := by
    rw [show 3*1+1=4 from rfl,childTap,show date 1=98 from rfl]
    omega
  have g := physical n 1
  dsimp only at g
  rw [e] at g
  exact g

theorem childBit : run (board n b) 98 (site n+113)=b := by
  have e := (top n b).run 98 15
  rw [frame,show site n+↑(15:Nat)+↑(98:Nat)=site n+113 by omega] at e
  rw [e]
  cases b <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend
