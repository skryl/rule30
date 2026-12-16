import Rule30.DoubleRelayBobbinTrackSoloFenceCallRow
import Rule30.DoubleRelayBobbinTrackPostDovetail

/-! Verify the source against the final tape. An intervention on the generated
bit alone changes the pin at first possible contact, leaving readiness intact. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Call
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

open Queue.Fast (Clock)

variable {s : Job} {p : Stage s} {x : Row}

theorem Fits.priority (h : Fits p x) :
    ∀ i≥p.ray,p.pilot i=x i := by
  have q := p.margin
  have g := room p
  exact fun i l => (p.ready.priority i l).trans (h.1 i (by omega))

theorem Fits.armed (h : Fits p x) (b : Bool) :
    let y := Wire.set (run x p.tick) (11+↑p.hops) b
    alarm y (p.hops-8) ∧
    (∀ j<p.hops-5, run y j 16=run x (p.tick+j) 16) ∧
    run y (p.hops-5) 16=(!b) := by
  have u := p.margin
  have l := room p
  have v : 10<p.hops := by
    have := Pulse.duration p
    have := p.room
    omega
  refine ⟨?_,fun j r => ?_,h.toggle b⟩
  · have r := h.announced
    have q : p.tick+(p.hops-8)=base p+2 := by unfold date at l;omega
    rw [←q] at r
    simp only [alarm,Nat.add_assoc,run_add x p.tick] at r
    unfold alarm
    rwa [Wire.earlier _ _ _ _ _ (by omega),Wire.earlier _ _ _ _ _ (by omega),
      Wire.earlier _ _ _ _ _ (by omega)]
  · rw [run_add,Wire.earlier _ _ _ _ _ (by omega)]

variable (s : Job)

theorem header (i : Int) (l : 11-(s.start:Int)<i) : row s i=s.east i :=
  ((show Keep s.east (row s) s.start from preserved s 0) i l).symm

theorem bounds (n : Nat) : n≤(stage s n).index ∧ s.payload.length≤rank s n := by
  have a := later s n
  have b := (stage s n).extent
  unfold Stage.index rank
  omega

theorem retained (j : Nat) :
    let c := (stage s j).clock
    ∀ i≥c.tap j,c.x i=row s i := by
  intro c i l
  have a := (bounds s j).1
  have b := s.high (stage s j).index
  have q : c.tap (3*s.rank (stage s j).index+1)<c.tap j := c.decreasing (by omega)
  exact (window s j).priority i (Int.le_trans (Int.le_of_lt q) l)

def clock : Clock where
  x := row s
  P := s.period
  d := 38
  E := 0
  B j := (stage s j).clock.distance j
  H i l := by
    have y : ∀j≥(38:Int),row s j=s.east j := fun j z => header s _ (by omega)
    rw [Ruler.same y _ _ l,s.header i l,y i l]
  L j := by
    let c := (stage s j).clock
    change Ruler.frame (row s) (c.P*2^j) (c.tap j)≠row s (c.tap j)
    rw [←Ruler.same (retained s j) _ _ (Int.le_refl _),
      ←retained s j _ (Int.le_refl _)]
    exact (c.change j).1

theorem current (n : Nat) :
    Reader.tick (clock s) s.source s.payload (rank s n)=tick s n ∧
      Reader.pin (clock s) s.source s.payload (rank s n)=11+↑(hops s n) := by
  obtain ⟨k,l⟩ := Reader.stable (stage s n).clock s.live (z:=clock s) rfl rfl (rank s n)
    (window s n).priority
  exact ⟨k.symm,l.symm.trans (stage s n).marker⟩

theorem generated (n : Nat) :
    ∃ j<rank s n, Dovetail.written s.source s.payload (rank s n) j
      (!run (row s) (visit s n) 16) ∧
      Reader.tick (clock s) s.source s.payload j<tick s n ∧
      Reader.pin (clock s) s.source s.payload j<11+↑(hops s n) ∧
      Reader.bit (clock s) s.source s.payload j=true := by
  obtain ⟨j,q,g⟩ := Dovetail.produced s.live (bounds s n).2
  have z := current s n
  have o := Reader.ordered (clock s) s.live q
  exact ⟨j,q,by rw [next,Bool.not_not];exact g,
    Nat.lt_of_lt_of_eq o.1 z.1,by rw [←z.2];exact o.2,
    (Reader.read _ s.live j).trans g.1⟩

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Call
