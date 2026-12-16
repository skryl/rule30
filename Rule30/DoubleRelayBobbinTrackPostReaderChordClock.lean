import Rule30.DoubleRelayBobbinTrackPostReaderChordLimit

/-! Every recovered moving tap is still present on one common installation. A designated appointment is later than the command which wrote its bit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Reader
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy hiding gap
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace Chord
open Dovetail (Tile Service)
open Resume (Record)
open Jobs (Job payload service accepts)
namespace Cast
variable (c : Cast)

theorem fresh (x : Row) (p : Nat) (g : 0<p) :
    Ruler.frame (c.sheet x) p ((c.tile p).edge-2*↑p)≠
      c.sheet x ((c.tile p).edge-2*↑p) := by
  have e := far p
  rw [←c.size] at e
  have l : (c.tile p).limit≤(c.tile p).edge-2*↑p := by unfold Tile.limit;omega
  rw [←Ruler.same (c.fixed p x) p _ l,←c.fixed p x _ l]
  exact (c.tile p).fresh _ g

theorem aperiodic (a : Job) (b : Int) {p : Nat} (h : 0<p) :
    ∃j<b,c.row a j≠c.row a (j-↑p) := by
  let n := p+(-b).toNat
  have e := far n
  rw [←c.size] at e
  have r : (c.tile n).edge<b := by unfold Tile.edge;unfold n at *;omega
  have q := (c.tile n).marker (service.east a)
  refine ⟨(c.tile n).edge,r,?_⟩
  unfold row
  rw [←c.fixed n _ _ (by unfold Tile.limit;omega),
    ←c.fixed n _ _ (by unfold Tile.limit;unfold n at e ⊢;omega),
    q.1,q.2 _ (by omega)]
  decide

def clock (a : Job) : Clock where
  x := c.row a
  d := 38
  P := service.period a
  E := 0
  B j := 923+(c.tile (service.period a*2^j)).stop+2*(service.period a*2^j)
  H i l := by
    have h : ∀j≥(38:Int),c.row a j=service.east a j :=
      fun j u => (c.tile (-j).toNat).header (service.east a) j u
    rw [Ruler.same h _ _ l,service.returns a i l,h _ l]
  L j := by
    let k := service.period a*2^j
    have q := c.fresh (service.east a) k (Nat.mul_pos (service.positive a) (Nat.two_pow_pos _))
    rw [show (38:Int)-↑(923+(c.tile k).stop+2*k:Nat)=(c.tile k).edge-2*↑k by
      unfold Tile.edge;omega]
    exact q

theorem moving (a : Job) (i : Nat) :
    bit (c.clock a) Penta.Pulse.source (payload a) i=
    heads Penta.Pulse.source (payload a) i :=
  Reader.read _ (service.ongoing a) i

theorem actual (n : Nat) :
    let a := c.choose n
    let i := command n
    let d := c.stamp n
    d.date=tick (c.clock a) Penta.Pulse.source (payload a) i+delay service a (c.tile n) (c.offset n) ∧
    d.site=(c.clock a).tap (3*i+1)+↑d.date := by
  intro a i d
  let z := (c.tile n).clock service a
  have e : ∀j≥z.tap (3*i+1),z.x j=(c.clock a).x j := by
    intro j l
    have u := (c.expansion n).2.2
    have k : ((c.tile n).clock service (c.choose n)).tap
        (3*((c.tile n).order service (c.choose n) (c.offset n)).rank+1)≤j := by
      rw [rank];exact l
    exact (preserve _ _ _ _ j k).symm.trans (c.through n j (Int.le_trans u l))
  obtain ⟨q,_⟩ := Reader.stable z (service.ongoing a) (z:=c.clock a) rfl rfl i e
  have f := Resume.preserve z (z:=c.clock a) rfl _ e
  change d.date=tick (c.clock a) service.source (service.payload a) i+_ ∧ _
  rw [←q,←f]
  unfold i a
  rw [←rank]
  exact ⟨rfl,shifted ..⟩

theorem generated (n : Nat) :
    let a := c.choose n
    let d := c.stamp n
    let w := payload a
    ∃j<command n,Dovetail.written Penta.Pulse.source w (command n) j
        (run (c.row a) d.date d.site) ∧
      tick (c.clock a) Penta.Pulse.source w j<d.date ∧
      bit (c.clock a) Penta.Pulse.source w j=true := by
  intro a d w
  have k : w.length≤command n := by
    have h := c.fits n
    have u := (room n).2.1
    change (payload (c.choose n)).length≤_
    unfold slot fromStop at u;omega
  obtain ⟨j,l,r⟩ := Dovetail.produced (service.ongoing a) k
  have q := (Reader.ordered (c.clock a) (service.ongoing a) l).1
  refine ⟨j,l,?_,?_,(c.moving a j).trans r.1⟩
  · rw [(c.delivered n).launch];exact r
  have z : tick (c.clock a) Penta.Pulse.source w j<tick (c.clock a) Penta.Pulse.source w (command n) := q
  exact Nat.lt_of_lt_of_le z (Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq (c.actual n).1.symm))

end Cast

end Chord

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
