import Rule30.DoubleRelayBobbinTrackQuietClamp
import Rule30.DoubleRelayBobbinTrackQuietCycles
import Rule30.DoubleRelayBobbinTrackLatchBeamLock

/-! A selected triple on a single installation. An external clock
uses the first two samples to enable the port. The third input is
the actual remaining contact. Even with the port disabled, all three
moving values survive. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Port
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open HiddenTile.Ivy.Fifo (Word)
open TrackBeacon (clock)
open Quiet (position)
open Solo
set_option Elab.async false

variable (P v : Word) (r : Nat → Nat) (k n : Nat)

def armed := read P v r k && read P v r (k+10)
def time := Quiet.lead (source P) (Weave.input v) r (k+20)
def offset := Quiet.Port.shift (k+20) (time P v r k) n+(!armed P v r k).toNat
def plate : Row :=
  if armed P v r k then Quiet.Port.place (source P) (Weave.input v) r (k+20) n
  else Quiet.Dock.block (time P v r k) n (fun i => Beam.row v (i-offset P v r k n))

theorem earlier :
    Beam.time P v r k<Beam.time P v r (k+10) ∧
    Beam.time P v r (k+10)<time P v r k := by
  have seq {i j : Nat} (l : i<j) : Beam.time P v r i<Beam.time P v r j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have e : Beam.time P v r j<Beam.time P v r (j+1) := Quiet.ordered ..
      by_cases d : i=j
      · rwa [d]
      exact Nat.lt_trans (ih (by omega)) e
  have a := seq (i:=k+10) (j:=k+19) (by omega)
  have b := seq (i:=k+19) (j:=k+20) (by omega)
  have c : time P v r k+1=Beam.time P v r (k+20) := Quiet.ahead ..
  exact ⟨seq (by omega),by omega⟩

theorem preserves (s : Nat) (i : Int) (l : position (k+20) s≤i) :
    run (plate P v r k n) s (i+offset P v r k n)=run (Beam.row v) s i := by
  cases h : armed P v r k
  · rw [plate,if_neg (by simp [h]),Quiet.Dock.higher _ _ _ _ _ (by
      unfold offset Quiet.Port.shift
      unfold position at l
      rw [h]
      simp only [Bool.not_false,Bool.toNat_true,Int.natCast_one]
      omega)]
    have e (u : Nat) (j : Int) :
        run (fun z => Beam.row v (z-offset P v r k n)) u j=
        run (Beam.row v) u (j-offset P v r k n) := by
      induction u generalizing j with
      | zero => rfl
      | succ u ih =>
        rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
        congr 2 <;> omega
    rw [e,Int.add_sub_cancel]
  rw [plate,if_pos h,offset,h]
  simp only [Bool.not_true,Bool.toNat_false,Int.natCast_zero,Int.add_zero]
  exact Quiet.Port.unchanged _ _ _ _ _ _ l

theorem contacts (j : Nat) (l : j≤k+20) :
    let t := Beam.time P v r j
    run (plate P v r k n) t (position j t+offset P v r k n)=read P v r j := by
  apply preserves
  unfold position
  rcases Nat.eq_or_lt_of_le l with rfl|u
  · omega
  have := clock.decreasing (show j+1<k+20+1 by omega)
  omega

theorem passive (h : armed P v r k=false) :
    Welcome.quiet (plate P v r k n) := by
  rw [plate,if_neg (by simp [h])]
  exact (Quiet.Dock.stopped ..).1

theorem selected :
    Welcome.seen (plate P v r k n) ↔ Alarm (read P v r) k := by
  cases h : armed P v r k
  · refine iff_of_false (Welcome.silent (passive _ _ _ _ _ h)) ?_
    rintro ⟨a,b,_⟩
    simp [armed,a,b] at h
  have e : read P v r k=true ∧ read P v r (k+10)=true := Bool.and_eq_true _ _ |>.mp h
  rw [plate,if_pos h,(Quiet.Port.station ..).2.1,Alarm,e.1,e.2,read,Quiet.retry_bits]
  simp

theorem first :
    let y := plate P v r k n
    let t := Welcome.arrival (time P v r k) n+43
    (Welcome.seen y → Welcome.five (Welcome.line y) t ∧ ∀s<t,¬Welcome.five (Welcome.line y) s) ∧
    (¬Welcome.seen y → Welcome.quiet y) := by
  cases h : armed P v r k
  · exact ⟨fun e => False.elim (Welcome.silent (passive _ _ _ _ _ h) e),
      fun _ => passive _ _ _ _ _ h⟩
  dsimp only
  rw [plate,if_pos h]
  have e := (Quiet.Port.station (Weave.input v) (k+20) n (source P) r).2.2
  exact ⟨fun u => (e.1 u).first,e.2⟩

theorem causal (h : armed P v r k=true) :
    let y := plate P v r k n
    let a := time P v r k
    let j := Gate.port a n+1
    run y (a+1) j=read P v r (k+20) ∧
    Quiet.Port.edit y a n (a+1) j= !read P v r (k+20) ∧
    ((∃s,Welcome.five (fun u => Quiet.Port.edit y a n u 73) s) ↔ ¬Welcome.seen y) := by
  dsimp only
  rw [plate,if_pos h,read,Quiet.retry_bits]
  have z := Quiet.Port.causal (source P) (Weave.input v) r (k+20) n
  exact ⟨z.1,z.2.1,Quiet.Port.flips ..⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Port
