import Rule30.DoubleRelayBobbinTrackPostClashFlight
import Rule30.DoubleRelayBobbinTrackPostResult

/-! The finite board keeps reporting indefinitely if we do not install
another flight. Its last complete source appointment agrees with the
infinite board, as does every earlier appointment. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Front
open TrackChime.Courier
open HiddenTile.Ivy.Fifo (Word)
open TrackTriplet (stream init)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

def placed (x : Row) (d : Record) (u b : Bool) : Prop :=
  Mask.Pin (Post.source (run x d.date) d.hops) (Mask.control d.hops) u b ∧ 20002≤d.hops

include h in
theorem install (a : Board P w) (i n : Nat) :
    placed (a.output i) (a.order i n) (prior P w i) (stream P w i) := by
  let d := a.order i n
  let u := permit a.clock P w i
  have r := Mask.ready a.x d.date d.hops u
  have e : run a.x d.date (here d.hops)=stream P w i := a.raw i n h
  rw [e] at r
  rw [←a.enabled i h]
  exact ⟨r,Bell.Clash.size h a i⟩

theorem armed (n : Nat) :
    placed (part h n).x (log h n) (prior P w (log h n).rank) (stream P w (log h n).rank) := by
  let live := fun b : Batch P w => placed b.board.x b.log (prior P w b.log.rank) (stream P w b.log.rank)
  have ready (a : Board P w) (i j : Nat) : live (commit h a i j) := install h a i j
  change live (batch h n)
  cases n <;> rw [batch] <;> exact ready _ _ _

theorem launch (n : Nat) :
    Sink.Launch (run (part h n).x (log h n).receipt) 0
      (prior P w (log h n).rank && stream P w (log h n).rank) := by
  obtain ⟨a,b⟩ := armed h n
  rw [Record.receipt,run_add]
  exact Mask.receipt a (by omega)

theorem persistent (n u : Nat) :
    Fast.marker (part h n).x ((log h n).landing+u) ↔
      Triple (Latch.initial P w) (Wheel.start h n) ∧ ∃m,u=36181+68144*m := by
  obtain ⟨a,b⟩ := armed h n
  rw [Record.landing,Record.receipt,Nat.add_assoc,Nat.add_assoc,Fast.marker,
    TagRelay.Apex.Beacon.shift,←Nat.add_assoc _ 482 u,←Wheel.qualified h n]
  exact Mask.reported a (by omega) u

/-- First untouched ray from the previous installation. -/
def edge (n : Nat) := (part h n).clock.tap (3*(log h (n+1)).rank+1)

theorem margins (n : Nat) :
    (log h (n+1)).west≤edge h n ∧ edge h n+↑(3*(log h (n+1)).rank+1)≤38 := by
  have e : (log h (n+1)).valid (part h n).clock P w :=
    (part h n).valid (calendar P.length w.length (n+1)) (n+1) h
  have f := e.2
  rw [pin,e.1] at f
  have g := (log h (n+1)).before
  have u : 164≤(log h (n+1)).site := by unfold Record.site here;omega
  refine ⟨?_,depth (part h n).clock _⟩
  unfold Record.west edge
  omega

theorem kept (n : Nat) (j : Int) (l : edge h n≤j) :
    (part h n).x j=(part h (n+1)).x j :=
  ((part h n).preserve (calendar P.length w.length (n+1)) h j l).symm

theorem intact (n : Nat) (j : Int) (l : edge h n≤j) : (part h n).x j=row h j :=
  (kept h n j l).trans (fixed h (n+1) j (Int.le_trans (margins h n).1 l))

theorem interim (n i : Nat) (l : i≤(log h (n+1)).rank) :
    let c := (part h n).clock
    tick c P w i=tick (clock h) P w i ∧ pin c P w i=pin (clock h) P w i ∧
      ∀t : Nat,∀j : Int,c.tap (3*i+1)+↑t≤j → run (part h n).x t j=run (row h) t j := by
  intro c
  have a : edge h n≤c.tap (3*i+1) := by
    rcases Nat.eq_or_lt_of_le l with e|e
    · rw [e];exact Int.le_refl _
    exact Int.le_of_lt (c.decreasing (by omega))
  have b : ∀j≥c.tap (3*i+1),c.x j=(clock h).x j :=
    fun j m => intact h n j (Int.le_trans a m)
  obtain ⟨f,g⟩ := same c h (z:=clock h) rfl rfl i b
  exact ⟨f,g,fun _ _ _ => light_cone (fun _ _ _ => b _ (by omega))⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Front
