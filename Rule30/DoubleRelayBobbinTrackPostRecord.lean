import Rule30.DoubleRelayBobbinTrackPostMaskRun
import Rule30.DoubleRelayBobbinTrackPostCost

/-! A finite observed flight. The stop date accounts for the last
probe of every possible marker start in the observation interval.
Agreement on an eastern half-line preserves the entire record,
including both physical one-cell interventions. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

structure Record where
  rank : Nat
  date : Nat
  hops : Nat
  copies : Nat

namespace Record
variable (d : Record)

def site := Post.here d.hops
def receipt := d.date+64360*d.hops
def landing := d.receipt+482
def range := 36181+68144*d.copies
def stop := d.landing+d.range+3286
def west := -884-(d.stop:Int)
def edit (x : Row) (i : Int) := Quiet.Beam.veto x d.date i
def valid (c : Clock) (P w : Word) :=
  tick c P w d.rank=d.date ∧ pin c P w d.rank=d.site

def wave (x : Row) (t : Nat) (b : Bool) :=
  run x t 164=b ∧ ∀u,u≤d.range →
    (Fast.marker x (t+482+u) ↔ b=true ∧ ∃m,u=36181+68144*m)

def seen (x : Row) (u b : Bool) :=
  run x d.date d.site=b ∧ run x d.date (d.site-2)=u ∧
  d.wave x d.receipt (u && b) ∧
  d.wave (d.edit x d.site) (64360*d.hops) (u && !b) ∧
  d.wave (d.edit x (d.site-2)) (64360*d.hops) (!u && b)

theorem before : d.date<d.landing ∧ d.landing≤d.stop := by
  unfold stop landing receipt;omega

variable {x y : Row}

theorem transfer (a : ∀j≥d.west,x j=y j) (t : Nat) (i : Int) (l : d.west+↑t≤i) :
    run x t i=run y t i :=
  light_cone (fun _ r _ => a _ (by omega))

theorem transferEdit (a : ∀j≥d.west,x j=y j) (q : Int) (t : Nat) (i : Int)
    (l : d.west+↑d.date+↑t≤i) : run (d.edit x q) t i=run (d.edit y q) t i := by
  apply light_cone
  intro j r _
  rw [edit,edit,Quiet.Beam.veto,Quiet.Beam.veto,d.transfer a _ _ (by omega)]

private theorem marker {u : Nat} (a : ∀j<3286,run x (u+j) (-884)=run y (u+j) (-884)) :
    Fast.marker x u ↔ Fast.marker y u := by
  unfold Fast.marker TagRelay.Apex.Beacon.found
  apply forall_congr'
  intro j
  apply forall_congr'
  intro l
  rw [show TagRelay.Apex.sensor=(-884:Int) from rfl,a j l]

private theorem stable {t : Nat} {b : Bool}
    (a : ∀s≤t+482+d.range+3286,∀j : Int,-884≤j → run x s j=run y s j)
    (g : d.wave x t b) : d.wave y t b := by
  refine ⟨(a _ (by omega) _ (by omega)).symm.trans g.1,?_⟩
  intro u l
  exact Iff.trans (marker (fun j h => (a _ (by omega) _ (by omega)).symm)) (g.2 u l)

theorem survives {u b : Bool} (a : ∀j≥d.west,x j=y j) (g : d.seen x u b) : d.seen y u b := by
  have s : 164≤d.site := by unfold site Post.here;omega
  have f := d.before
  refine ⟨(d.transfer a _ _ (by unfold west;omega)).symm.trans g.1,
    (d.transfer a _ _ (by unfold west;omega)).symm.trans g.2.1,
    d.stable ?_ g.2.2.1,d.stable ?_ g.2.2.2.1,d.stable ?_ g.2.2.2.2⟩
  · intro t p i l
    exact d.transfer a _ _ (by unfold west stop landing;omega)
  all_goals
    intro t p i l
    exact d.transferEdit a _ _ _ (by unfold west stop landing receipt;omega)

end Record
end Rule30.DoubleRelay.Bobbin.Track.Post.Resume
