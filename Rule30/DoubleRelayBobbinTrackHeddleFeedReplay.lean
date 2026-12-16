import Rule30.DoubleRelayBobbinTrackHeddleFeedFilm
import Rule30.PentaBridgeAlarm

/-! Both inputs use the same control. Replay the data-dependent appendant write, and record the next full 11-tick register response on each edited and ordinary trajectory. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit inspect interior)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Fir (view view_run)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Bridge
open Penta
open Rotor.Front.Pair.Compass.Queue.Flare (Pin.past)
open Quick.Seven.Library.Steer.Back (repair restore)
open Penta.Bridge (rawBits raw q packed)
open Quiet.Beam (veto)

open Penta.Bridge (loaded born active calendar cursor taps date input)
variable (s : Plug) (b : Bool)

theorem retained : Veil.Past.Retains q (raw b) (panel s b) 2 := by
  intro j l u
  have g : -27≤q.tap (Veil.rank j) := by
    have v : q.tap (Veil.rank 2)= -27 := taps 2
    rcases Nat.eq_or_lt_of_le l with rfl|a
    · rw [v];exact Int.le_refl _
    exact v ▸ Int.le_of_lt (q.decreasing (show Veil.rank j<Veil.rank 2 by
      unfold Veil.rank;omega))
  let z := q.tap (Veil.rank j)+↑(q.P*u)
  change run (panel s b) (q.P*u) z=run (raw b) (q.P*u) z
  exact stream s b _ _ (by unfold z;omega)

theorem replay (i : Fin 3) :
    let t := Veil.opening Penta.Bridge.program q (panel s b) 2 i.val
    t=calendar b i.val ∧
    Veil.head q (panel s b) t=(Penta.Bridge.tape b i.val).head?.getD false :=
  ⟨(Veil.Past.openings (Penta.Bridge.loaded b) (born b).1 (retained s b) (Nat.le_of_lt_succ i.isLt)).trans
    (Penta.Bridge.date b i),Veil.Past.liveRead (Penta.Bridge.loaded b) (born b).1 (retained s b)
    (Nat.le_of_lt_succ i.isLt)⟩

theorem issue :
    let t := Veil.opening Penta.Bridge.program q (panel s b) 2 b.toNat
    Veil.write Penta.Bridge.program q (panel s b) t=[b] ∧ Veil.origin t=2 ∧ Veil.width t=2 := by
  let i : Fin 3 := ⟨b.toNat,by cases b <;> decide⟩
  have z := Penta.Bridge.issue b
  have u := Penta.Bridge.replay b i
  have v := replay s b i
  dsimp only [i] at u v z ⊢
  rw [Veil.write,u.2,u.1] at z
  rw [Veil.write,v.2,v.1]
  exact z

theorem physical (i : Fin 3) :
    run (board s b) (Penta.Bridge.epoch b i.val) (offset s+Penta.Bridge.site b i.val)=
      (Penta.Bridge.tape b i.val).head?.getD false := by
  rw [board,view_run,view,Int.neg_add_cancel_left,stream]
  · exact Penta.Bridge.sample b i
  have : Penta.Bridge.dist i.val≤27 :=
    (show ∀j : Fin 3,Penta.Bridge.dist j.val≤27 by decide) i
  unfold Penta.Bridge.site;omega

theorem first (e : Bool) :
    run (receive direct b e) 2 2=(b ^^ e) ∧
    run (receive direct b e) 11 2=(b || e) := by
  have r := armed direct b e
  have a : receive direct b e 2=(b ^^ e) := output direct b e
  have d : Packet.Has (receive direct b e) 2 56 (cap b e) := window direct b e
  have l : receive direct b e 3=true := by
    have v : (cap b e).testBit 1=receive direct b e 3 := d 1 (by decide)
    rw [←v];cases b <;> cases e <;> decide +kernel
  constructor
  · simp [r.pair.2.2,a,l]
  have v : (Link.next (cap b e)).testBit 0=run (receive direct b e) 11 2 :=
    Link.advance r (n:=45) d 0 (by decide)
  rw [←v]
  cases b <;> cases e <;> decide +kernel

theorem causal :
    run (board direct b) 7174 2=b ∧
    run (veto (board direct b) 2776 4389) 4398 2=true := by
  have a := (first b false).2
  rw [unchanged,←run_add,Bool.or_false] at a
  have c := (first b true).2
  rw [receive,during,if_pos rfl,←run_add,Bool.or_true] at c
  exact ⟨a,c⟩

end Bridge

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
