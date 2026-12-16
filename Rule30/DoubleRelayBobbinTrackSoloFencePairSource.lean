import Rule30.DoubleRelayBobbinTrackSoloFencePairAlarm

/-! The initial high responsible for each generated report occurs on an earlier appointment of this very same orbit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Pair
variable (s : Job)

theorem retained (j : Nat) :
    let c := (tune (stage s j)).clock
    ∀i≥c.tap j,c.x i=(row s) i := by
  intro c i l
  have b := bounds s j
  have q : c.tap (3*s.rank (index s j)+1)<c.tap j := c.decreasing (by omega)
  have w := Int.le_trans (Int.le_of_lt q) l
  change (tune (stage s j)).clock.tap (3*(stage s j).rank+1)≤i at w
  rw [tap] at w
  exact (window s j).priority i w

def clock : Clock where
  x := (row s)
  P := s.period
  d := 38
  E := 0
  B j := (tune (stage s j)).clock.distance j
  H i l := by
    have y : ∀j≥(38:Int),(row s) j=s.east j := fun j z => (preserved s _ (by omega)).symm
    rw [Ruler.same y _ _ l,s.header i l,y i l]
  L j := by
    let c := (tune (stage s j)).clock
    change Ruler.frame (row s) (c.P*2^j) (c.tap j)≠(row s) (c.tap j)
    rw [←Ruler.same (retained s j) _ _ (Int.le_refl _),
        ←retained s j _ (Int.le_refl _)]
    exact (c.change j).1

theorem current (n : Nat) :
    let i := s.rank (index s n)
    Reader.tick (clock s) s.source s.payload i=tick s n ∧
      Reader.pin (clock s) s.source s.payload i=11+↑(hops s n) := by
  intro i
  obtain ⟨k,l⟩ := Reader.stable (tune (stage s n)).clock s.live (z:=(clock s)) rfl rfl i
    (by rw [show i=(stage s n).rank from rfl,tap];exact (window s n).priority)
  exact ⟨k.symm,l.symm.trans (pin (stage s n))⟩

theorem commands (i : Nat) :
    Reader.bit (clock s) s.source s.payload i=heads s.source s.payload i :=
  Reader.read _ s.live i

/-- The delivered digit is an actual appendant bit. The high which wrote
it is present on an earlier rank of this very same unedited orbit. -/
theorem generated (n : Nat) :
    let i := s.rank (index s n)
    ∃j<i,Dovetail.written s.source s.payload i j (!run (row s) (receipt s n) 11) ∧
      Reader.tick (clock s) s.source s.payload j<tick s n ∧
      Reader.pin (clock s) s.source s.payload j<11+↑(hops s n) ∧
      run (row s) (Reader.tick (clock s) s.source s.payload j)
        (Reader.pin (clock s) s.source s.payload j)=true := by
  intro i
  obtain ⟨j,q,g⟩ := Dovetail.produced s.live (bounds s n).2.2.1
  have z := current s n
  have o := Reader.ordered (clock s) s.live q
  exact ⟨j,q,by rw [delivered s,Bool.not_not];exact g,
    Nat.lt_of_lt_of_eq o.1 z.1,by rw [←z.2];exact o.2,
    (commands s j).trans g.1⟩

end Pair

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
