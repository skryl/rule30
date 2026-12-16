import Rule30.DoubleRelayBobbinTrackSoloFenceAlarm
import Rule30.DoubleRelayBobbinTrackPostDovetail

/-! All dyadic moving ranks on the completed row, including the earlier highs responsible for each later transmission. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Job
variable (s : Job)

theorem retained (j : Nat) :
    let c := (s.stage j).clock
    ∀i≥c.tap j,c.x i=s.row i := by
  intro c i l
  have b := s.bounds j
  have q : c.tap (3*s.rank (s.index j)+1)<c.tap j := c.decreasing (by omega)
  exact (s.window j).priority i (Int.le_trans (Int.le_of_lt q) l)

def clock : Clock where
  x := s.row
  P := s.period
  d := 38
  E := 0
  B j := (s.stage j).clock.distance j
  H i l := by
    have y : ∀j≥(38:Int),s.row j=s.east j := fun j z => (s.preserved _ (by omega)).symm
    rw [Ruler.same y _ _ l,s.header i l,y i l]
  L j := by
    let c := (s.stage j).clock
    change Ruler.frame s.row (c.P*2^j) (c.tap j)≠s.row (c.tap j)
    rw [←Ruler.same (s.retained j) _ _ (Int.le_refl _),
        ←s.retained j _ (Int.le_refl _)]
    exact (c.change j).1

theorem current (n : Nat) :
    let i := s.rank (s.index n)
    Reader.tick s.clock s.source s.payload i=s.tick n ∧
      Reader.pin s.clock s.source s.payload i=11+↑(s.hops n) := by
  intro i
  obtain ⟨k,l⟩ := Reader.stable (s.stage n).clock s.live (z:=s.clock) rfl rfl i
    (s.window n).priority
  exact ⟨k.symm,l.symm.trans (s.stage n).marker⟩

theorem commands (i : Nat) :
    Reader.bit s.clock s.source s.payload i=heads s.source s.payload i :=
  Reader.read _ s.live i

/-- The delivered digit is an actual appendant bit. The high which wrote
it is present on an earlier rank of this very same unedited orbit. -/
theorem generated (n : Nat) :
    let i := s.rank (s.index n)
    ∃j<i,Dovetail.written s.source s.payload i j (!run s.row (s.receipt n) 11) ∧
      Reader.tick s.clock s.source s.payload j<s.tick n ∧
      Reader.pin s.clock s.source s.payload j<11+↑(s.hops n) ∧
      run s.row (Reader.tick s.clock s.source s.payload j)
        (Reader.pin s.clock s.source s.payload j)=true := by
  intro i
  obtain ⟨j,q,g⟩ := Dovetail.produced s.live (s.bounds n).2.2.1
  have z := s.current n
  have o := Reader.ordered s.clock s.live q
  exact ⟨j,q,by rw [s.delivered,Bool.not_not];exact g,
    Nat.lt_of_lt_of_eq o.1 z.1,by rw [←z.2];exact o.2,
    (s.commands j).trans g.1⟩

end Job

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
