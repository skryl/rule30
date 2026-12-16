import Rule30.DoubleRelayBobbinTrackSoloFenceKnockRow

/-! Each received bit is an actual appendant symbol. The source rank that
wrote it is an earlier physical high on this very row. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

open Queue.Fast (Clock)
open Pair (tune tap pin)
variable (s : Job)

theorem header (i : Int) (l : 11-(s.start:Int)<i) : row s i=s.east i :=
  ((show Keep s.east (row s) s.start from fixed s 0) i l).symm

theorem bounds (n : Nat) : n≤(stage s n).index ∧ s.payload.length≤rank s n := by
  have a := later s n
  have b := (stage s n).extent
  unfold Stage.index rank
  omega

theorem retained (j : Nat) :
    let c := (tune (stage s j)).clock
    ∀i≥c.tap j,c.x i=(row s) i := by
  intro c i l
  have b := bounds s j
  have r := s.high (stage s j).index
  have q : c.tap (3*s.rank ((stage s j).index)+1)<c.tap j := c.decreasing (by omega)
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
    have y : ∀j≥(38:Int),(row s) j=s.east j := fun j z => header s _ (by omega)
    rw [Ruler.same y _ _ l,s.header i l,y i l]
  L j := by
    let c := (tune (stage s j)).clock
    change Ruler.frame (row s) (c.P*2^j) (c.tap j)≠(row s) (c.tap j)
    rw [←Ruler.same (retained s j) _ _ (Int.le_refl _),
        ←retained s j _ (Int.le_refl _)]
    exact (c.change j).1

theorem current (n : Nat) :
    let i := s.rank ((stage s n).index)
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
    let i := s.rank ((stage s n).index)
    ∃j<i,Dovetail.written s.source s.payload i j (!run (row s) (visit s n) 11) ∧
      Reader.tick (clock s) s.source s.payload j<tick s n ∧
      Reader.pin (clock s) s.source s.payload j<11+↑(hops s n) ∧
      run (row s) (Reader.tick (clock s) s.source s.payload j)
        (Reader.pin (clock s) s.source s.payload j)=true := by
  intro i
  obtain ⟨j,q,g⟩ := Dovetail.produced s.live (bounds s n).2
  have z := current s n
  have o := Reader.ordered (clock s) s.live q
  exact ⟨j,q,by rw [data s,Bool.not_not];exact g,
    Nat.lt_of_lt_of_eq o.1 z.1,by rw [←z.2];exact o.2,
    (commands s j).trans g.1⟩


theorem intervention (n : Nat) (b : Bool) :
    let y := Wire.set (run (row s) (tick s n)) (11+↑(hops s n)) b
    (∀ j<hops s n,run y j 11=run (row s) (tick s n+j) 11) ∧
      bell y (hops s n-5) ∧ run y (hops s n) 11=(!b) := by
  let y := Wire.set (run (row s) (tick s n)) (11+↑(hops s n)) b
  have same (j : Nat) (l : j<hops s n) : run y j 11=run (row s) (tick s n+j) 11 := by
    rw [run_add]
    exact Wire.earlier _ _ _ _ _ (by omega)
  have q : 100<hops s n := (Pair.spacious _).1
  have t : visit s n=tick s n+hops s n := rfl
  have a : bell (row s) (tick s n+(hops s n-5)) := (window s n).last
    (show tick s n+(hops s n-5)+5=visit s n by omega)
  refine ⟨same,?_,(window s n).toggle b⟩
  change bell y _
  rw [bell,same _ (by omega),same _ (by omega),same _ (by omega),
    same _ (by omega),same _ (by omega)]
  simpa only [bell,Nat.add_assoc] using a

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
