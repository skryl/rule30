import Rule30.TrackLyricIntervalCode
import Rule30.PentaTollEastStrikeGridFifoPositive
import Rule30.TrackLyricLeap

/-! A stationary report on the ordinary orbit for the editable eight-rule
Latch on the interval family. The installation uses the padded raw letters
alone. The compiler implements the selector and a one-bit quotient of the
remaining dynamics. It does not materialize later source tapes. -/
namespace Rule30.TrackLyric.Interval
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track
open Penta.Toll.East.StrikeGrid
open Penta.Toll.East.StrikeGrid.Fifo
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 950

def mount (w : Word) := Positive.install (pad true w)
def width (w : Word) := 6*(w.length/4)+2
def dates (w : Word) (lag t : Nat) := ∃d,t=524288*(width w+d)+lag

variable {w : Word} {a b c : Nat}

theorem generated (s : Word) : (produced s).count true=s.count true := by
  unfold produced
  rw [List.count_cons]
  change (s.flatMap (emit (payload++[false]))).count true=s.count true
  induction s with
  | nil => rfl
  | cons v s ih =>
    rw [List.flatMap_cons,List.count_append,ih]
    cases v <;> simp [emit,payload,List.count_cons,Nat.add_comm]

/-- Every word of width 4n+1, with no interval promise. The original
Cyclic receiver reports that no high survives the first two sweeps. -/
theorem generation (h : w.length%4=1) (u : Word) (t : Nat) :
    Plate.alarm.fires (run ((Cyclic.install (pad false w)).row u) t) ↔
      (step.state (false,w) 2).2.count true=0 ∧ dates w 69537 t := by
  rw [Cyclic.criterion,(layout false w h).2,second _ h]
  change (selected w).count true=0 ∧ _ ↔ (produced (selected w)).count true=0 ∧ _
  rw [generated,(layout false w h).1];rfl

/-- The original letters are observable in the physical head register.
Bit two records whether every active letter so far was low after inversion. -/
theorem registers (u : Word) {k : Nat} (l : k<(pad true w).length) :
    let r := run ((mount w).row u) (524288*k)
    r 7=(pad true w)[k] ∧ r 2=(!Cyclic.flag (pad true w) k) :=
  Positive.front u l

theorem test (h : w.length%4=1) (e : selected w=band a b c) (l : 5≤w.length) :
    0<Cyclic.count (pad true w) (pad true w).length ↔ rings w := by
  rw [(layout true w h).2,criterion h e l,e]
  change 0<(band a b c).count false ↔ _
  rw [missing]

theorem plate (h : w.length%4=1) (e : selected w=band a b c) (l : 5≤w.length)
    (u : Word) (t : Nat) :
    Plate.alarm.fires (run ((mount w).row u) t) ↔ rings w ∧ dates w 69537 t := by
  rw [mount,Positive.criterion,test h e l,(layout true w h).1]
  rfl

theorem event (h : w.length%4=1) (e : selected w=band a b c) (l : 5≤w.length)
    (t lag : Nat) :
    (∃k,t=524288*k+lag ∧ Positive.report (pad true w) k=true) ↔
      rings w ∧ dates w lag t := by
  simp only [Positive.report,decide_eq_true_eq,test h e l]
  simp only [(layout true w h).1]
  change (∃k,t=524288*k+lag ∧ width w≤k ∧ rings w) ↔ _
  constructor
  · rintro ⟨k,d,a,p⟩
    exact ⟨p,k-width w,by omega⟩
  rintro ⟨p,d,g⟩
  exact ⟨width w+d,g,by omega,p⟩

theorem oneSite (h : w.length%4=1) (e : selected w=band a b c) (l : 5≤w.length)
    (u : Word) (t : Nat) :
    Sparse.probe ((mount w).row u) t ↔ rings w ∧ dates w 70515 t :=
  (Positive.pulse _ _ _).trans (event h e l _ _)

theorem oneBit (h : w.length%4=1) (e : selected w=band a b c) (l : 5≤w.length)
    (t : Nat) :
    run ((mount w).row []) t (TrackLyric.Leap.site t)=true ↔ rings w ∧ dates w 69556 t := by
  have z : TrackLyric.Leap.clear ((mount w).row []) 8 := by
    intro j r
    rw [mount,Positive.east _ _ _ r];simp
  rw [TrackLyric.Leap.pin z,←event h e l]
  apply exists_congr
  intro k
  rw [mount,(Positive.slot (Positive.runs (Positive.seed _ []) k)).contact]

theorem late (h : w.length%4=1) (e : selected w=band a b c) (l : 5≤w.length)
    (u : Word) (cut : Nat) :
    (∃j,cut≤j ∧ Triple (source w) j) ↔
      ∃t,cut≤t ∧ t<max cut (524288*width w)+524288 ∧
        Plate.alarm.fires (run ((mount w).row u) t) := by
  rw [tails h e l,←criterion h e l]
  constructor
  · intro r
    let d := (cut+454750)/524288-width w
    exact ⟨524288*(width w+d)+69537,by unfold d;omega,by unfold d;omega,
      (plate h e l u _).mpr ⟨r,d,rfl⟩⟩
  rintro ⟨t,_,_,g⟩
  exact ((plate h e l u t).mp g).1

end Rule30.TrackLyric.Interval
