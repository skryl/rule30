import Rule30.DoubleRelayBobbinTrackPostSeamPulse

/-! One physical initial cell suppresses the stationary pulse.
Every earlier site of that column, every earlier source reading
and the whole aperture are unchanged. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Seam
open TrackChime
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option Elab.async false
set_option maxHeartbeats 1200000
open Resume (Record Board)
open TagRelay.Apex.Fixed (baseline)
open HiddenTile.Ivy.Fifo (Word)
set_option maxRecDepth 1750

def pin (d : Record) := location d-↑d.date
def flip (d : Record) (x : Row) := Quiet.Beam.veto x 0 (pin d)

theorem coordinate (d : Record) : pin d= -884-↑(alarm d) := by
  rw [pin,site,arrival,exactOffset,Record.receipt]
  omega

theorem defect (d : Record) (x : Row) : Rightmost x (flip d x) (pin d) := by
  refine ⟨?_,fun j l => ?_⟩
  · rw [flip,Quiet.Beam.veto,if_pos rfl,run]
    cases x (pin d) <;> decide
  rw [flip,Quiet.Beam.veto,if_neg (by omega),run]

theorem ridge (d : Record) (x : Row) :
    Rightmost (run x d.date) (run (flip d x) d.date) (location d) := by
  have h := (defect d x).after d.date
  rwa [pin,Int.sub_add_cancel] at h

theorem firstAt (d : Record) (x : Row) :
    FirstAt x (flip d x) (-884) (alarm d) :=
  (defect d x).firstAt (by rw [coordinate];omega)

theorem cleared {d : Record} {x : Row} (a : heard d x) :
    ∀t≤14038,run (flip d x) (d.landing+t) (-884)=baseline t := by
  intro t l
  by_cases e : t=14038
  · subst t
    exact (firstAt d x).symm.flip.trans
      ((congrArg Bool.not (rawHigh a)).trans off.symm)
  rw [←(firstAt d x).before _ (by unfold alarm;omega),a t l,decide_eq_false e,Bool.xor_false]

theorem saved (d : Record) (x : Row) {t : Nat} {j : Int} (l : t<alarm d) (r : -884≤j) :
    run x t j=run (flip d x) t j :=
  ((defect d x).after t).2 _ (by rw [coordinate];omega)

theorem continuing {d : Record} {x : Row} (a : Placed d x) (j : Int)
    (l : point d.hops≤j) (r : j<0) :
    run (flip d x) d.date (origin d.hops+j)=Courier.control 0 j := by
  have b : run x d.date (origin d.hops+j)=supply d.hops j :=
    a j (by unfold point at l;have := range.1;omega) r
  rcases show point d.hops=j ∨ point d.hops<j by omega with e|e
  · subst j
    have p := (ridge d x).1
    unfold location at p
    have u : supply d.hops (point d.hops)≠Courier.control 0 (point d.hops) := track _
    rw [b] at p
    exact (Bool.eq_not_of_ne p.symm).trans (Bool.eq_not_of_ne u.symm).symm
  rw [←(ridge d x).2 _ (by unfold location;omega),b,inner _ e r]

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

theorem erase (n : Nat) :
    let d := Resume.log h n
    let x := Resume.row h
    run x (alarm d) (-884)=true ∧
    run (flip d x) (alarm d) (-884)=false ∧
    (∀t<alarm d,∀j≥(-884:Int),run x t j=run (flip d x) t j) ∧
    (∀j : Int,point d.hops≤j → j<0 →
      run (flip d x) d.date (origin d.hops+j)=Courier.control 0 j) := by
  intro d x
  exact ⟨high h n,(cleared (every h n) 14038 (by decide)).trans off,
    fun _ a _ b => saved d x a b,continuing (limit h n)⟩

theorem readings (n i : Nat) (l : i≤(Resume.log h n).rank) :
    let d := Resume.log h n
    let x := Resume.row h
    let c := Resume.clock h
    run x (Resume.tick c P w i) (Resume.pin c P w i)=
      run (flip d x) (Resume.tick c P w i) (Resume.pin c P w i) := by
  intro d x c
  have s : Resume.tick c P w d.rank=d.date := (Resume.all h n).1.1
  have t : Resume.tick c P w i≤d.date := by
    rcases show i=d.rank ∨ i<d.rank by unfold d;omega with e|e
    · rw [e];exact Nat.le_of_eq s
    exact Nat.le_of_lt (Nat.lt_of_lt_of_eq (Resume.ordered c h e).1 s)
  have m := Resume.roomy c h rfl i
  exact saved d x (by unfold alarm Record.landing Record.receipt;omega) (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Post.Seam
