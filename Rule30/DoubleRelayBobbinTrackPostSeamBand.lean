import Rule30.DoubleRelayBobbinTrackPostSeamPair
import Rule30.DoubleRelayBobbinTrackPostLimit

/-! The finite preloaded cone actually used in Resume
contains every cell needed for the seam test. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Seam
open TrackChime
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option Elab.async false
set_option maxHeartbeats 1200000
open Resume (Record Board)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

def origin (k : Nat) : Int := 160+↑k
def Placed (d : Record) (x : Row) := Band x d.date (origin d.hops) d.hops

theorem aperture (x : Row) (t k : Nat) (b : Bool) :
    Band (Mask.row x t k b) t (origin k) k := by
  intro j _ r
  rw [Match,Mask.contact,Mask.launch,if_pos (by unfold origin here;omega),Mask.plate,
    if_neg (by unfold origin here;omega),target,if_pos (by unfold origin here;omega),
    show origin k+j-(here k-4)=j by unfold origin here;omega]
  rfl

theorem within (d : Record) (j : Int) (l : seam d.hops-20002≤j) :
    d.west+↑d.date≤origin d.hops+j := by
  unfold Record.west Record.stop Record.range Record.landing Record.receipt origin
  unfold seam at l
  omega

theorem transfer {x y : Row} (d : Record) (e : ∀j≥d.west,x j=y j)
    (b : Placed d x) : Placed d y := by
  intro j l r
  rw [Match,←d.transfer e _ _ (within d j l)]
  exact b j l r

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

theorem commit (a : Board P w) (i n : Nat) :
    let u := Resume.commit h a i n
    Placed u.log u.board.x :=
  aperture a.x _ _ _

theorem batch (n : Nat) :
    Placed (Resume.log h n) (Resume.part h n).x := by
  cases n
  · exact commit h _ _ _
  · exact commit h _ _ _

theorem limit (n : Nat) :
    Placed (Resume.log h n) (Resume.row h) :=
  transfer _ (Resume.fixed h n) (batch h n)

include h in
theorem growth (c : Clock) (d : Record) (r : c.d=38) (g : d.valid c P w) :
    d.rank≤d.hops ∧ d.date≤2*d.hops+126 := by
  have m := (Resume.interval c h d.rank).1
  have u := Resume.size c d.rank
  have f := Resume.gap_le c d.rank
  have e := Resume.depth c (3*d.rank+1)
  have p := g.2
  rw [g.1] at m
  rw [Resume.pin,g.1,Record.site,here,Clock.tap,r] at p
  rw [Clock.tap,r] at e
  unfold Resume.gap at f
  omega

theorem bounds (n : Nat) :
    n≤(Resume.log h n).hops ∧ (Resume.log h n).date≤2*(Resume.log h n).hops+126 := by
  have a := growth h (Resume.clock h) _ rfl (Resume.all h n).1
  have u := Resume.rank h n
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Seam
